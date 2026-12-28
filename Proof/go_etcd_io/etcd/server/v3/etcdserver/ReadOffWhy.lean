/-
**At an auth-off member no request is refused by the auth checks** (moved out of `api/v3rpc/KVNoRefusalOff.lean`,
2026-12-22, #102 item 9: the health checks, which do not import `v3rpc`, need it too; written for hServe kvNR,
2026-12-10). At the deployment's auth setting `false` (`isServerReadM false`) the store still runs in the mode
`on`, but records no enabled auth state (`readOff_authStateAt`, from `authStateAt_disabled`). So:
* each reason for a refusal is impossible (`readOff_rangeWhy`, `readOff_txnWhy`, `readOff_adminWhy`), given that
  the TLS fallback is off where `doSerialize`'s revision check could use it;
* `IsAuthEnabled` answers `false` (`readOff_isAuthEnabled`), so `WithRoot(ctx)` returns `ctx`
  (`auth.authStore.WithRoot.spec`).

Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RevokeCtx
-- `srvRevokeBuilt`'s body, sealed there (`srvRevokeBuilt_authStore`)
import all Proof.go_etcd_io.etcd.server.v3.etcdserver.RevokeCtx
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ReadWhy
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AuthReqDerive

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace v3rpc

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3 go_etcd_io.etcd.server.v3.etcdserver

section proofs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **An auth-off member's store records no enabled auth state** (as `isServerReadM_enabledFrom_true`). -/
theorem readOff_authStateAt (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) (γa : auth.AuthNames)
    (i : Nat) (st : auth.AuthState) (hγa : E.authMode = .on γa) (hen : st.enabled = true) :
    isServerReadM (GF := GF) false s E γr ⊢ auth.authStateAt γa i st ={⊤}=∗ False := by
  iintro #Hr #Hs
  ihave %hau := isServerReadM_au false s E γr $$ Hr
  ihave #Hki : srvKVInvsU s E γr $$ [Hr]
  · iunfold isServerReadM at Hr
    icases Hr with ⟨%vr, Hr⟩
    iunfold srvReadFieldsAtM at Hr
    icases Hr with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, #Hk, -⟩
    iexact Hk
  ihave #Hkv : srvKVInvs E γr $$ []
  · iunfold srvKVInvsU at Hki; icases Hki with ⟨#Hk, -⟩; iexact Hk
  iunfold srvKVInvs at Hkv
  icases Hkv with ⟨#Hkvi, -, #Hrl, #Htie, -⟩
  imod authStateAt_disabled E γr γa i st hγa hau $$ [$Hrl $Hkvi $Htie $Hs] with %hd
  rw [hen] at hd
  cases hd

/-- An enabled verdict at an auth-off member is impossible. -/
theorem readOff_verdict (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) (γa : auth.AuthNames)
    (n : Nat) (hγa : E.authMode = .on γa) :
    isServerReadM (GF := GF) false s E γr ⊢ auth.enabledVerdictFrom (.on γa) n true ={⊤}=∗ False := by
  iintro #Hr #Hv
  iunfold auth.enabledVerdictFrom at Hv
  icases Hv with ⟨%j, %st, #Hst, %hb⟩
  iapply readOff_authStateAt s E γr γa j st hγa hb.2.symm $$ Hr Hst

/-- The request side's reasons need an enabled verdict. -/
theorem readOff_reqSideWhy (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) (γa : auth.AuthNames)
    (n : Nat) (tok : Option GoString) (err : GoInterface) (hγa : E.authMode = .on γa) :
    isServerReadM (GF := GF) false s E γr ⊢ reqSideWhy (.on γa) n tok err ={⊤}=∗ False := by
  iintro #Hr #Hq
  iunfold reqSideWhy at Hq
  icases Hq with ⟨#Hv, -⟩
  iapply readOff_verdict s E γr γa n hγa $$ Hr Hv

/-- A closed store's answer needs an enabled verdict too (#102 item 6, 2026-12-22). -/
theorem readOff_authStopped (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) (γa : auth.AuthNames)
    (err : GoInterface) (hγa : E.authMode = .on γa) :
    isServerReadM (GF := GF) false s E γr ⊢ auth.authStopped (.on γa) err ={⊤}=∗ False := by
  iintro #Hr #Hs
  iunfold auth.authStopped at Hs
  icases Hs with ⟨-, -, #Hv, -⟩
  iapply readOff_verdict s E γr γa 0 hγa $$ Hr
  iapply auth.enabledVerdictFrom_zero (.on γa) true $$ Hv

/-- The permission check's reasons need an enabled verdict or an enabled auth state. -/
theorem readOff_permWhy (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) (γa : auth.AuthNames)
    (n : Nat) (tok : Option GoString) (err : GoInterface)
    (info : go_etcd_io.etcd.server.v3.auth.AuthInfo) (key rangeEnd : GoString) (op : auth.PermType)
    (hγa : E.authMode = .on γa) :
    isServerReadM (GF := GF) false s E γr ⊢
      permWhy s (.on γa) n tok err info key rangeEnd op ={⊤}=∗ False := by
  iintro #Hr #Hp
  iunfold permWhy at Hp
  icases Hp with (#Hq | ⟨-, #Hpr⟩)
  · iapply readOff_reqSideWhy s E γr γa n tok err hγa $$ Hr Hq
  · iunfold auth.permRefusalFrom at Hpr
    icases Hpr with ⟨⟨%i, %sf, #Hsf, %hsf⟩, -⟩
    iapply readOff_authStateAt s E γr γa i sf hγa hsf.2 $$ Hr Hsf

/-- **The admin guard's reasons are impossible at an auth-off member** (hServe G4′, 2026-12-12): the
request side's need an enabled verdict, `auth.adminRefusalFrom` an enabled auth state. -/
theorem readOff_adminWhy (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) (n : Nat)
    (tok : Option GoString) (err : GoInterface) :
    isServerReadM (GF := GF) false s E γr ⊢ adminWhy s E.authMode n tok err ={⊤}=∗ False := by
  iintro #Hr #Hw
  ihave %hon := isServerReadM_authOn false s E γr $$ Hr
  obtain ⟨γa, hγa⟩ := hon
  ihave #Hw' : adminWhy s (.on γa) n tok err $$ [Hw]
  · rw [← hγa]; iexact Hw
  iunfold adminWhy at Hw'
  icases Hw' with (#Hq | ⟨%info, -, #Har⟩ | #Hs)
  · iapply readOff_reqSideWhy s E γr γa n tok err hγa $$ Hr Hq
  · iunfold auth.adminRefusalFrom at Har
    icases Har with ⟨⟨%i, %sf, #Hsf, %hsf⟩, -⟩
    iapply readOff_authStateAt s E γr γa i sf hγa hsf.2 $$ Hr Hsf
  · iapply readOff_authStopped s E γr γa err hγa $$ Hr Hs

/-- The old-revision reason needs an enabled verdict or the TLS fallback. -/
theorem readOff_oldRevWhy (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) (γa : auth.AuthNames)
    (n : Nat) (tok : Option GoString) (err : GoInterface) (hγa : E.authMode = .on γa) :
    isServerReadM (GF := GF) false s E γr ⊢
      (srvCfgFieldAddr s go!"ClientCertAuthEnabled" ↦□ false : IProp GF) -∗
      oldRevWhy s γa n tok err ={⊤}=∗ False := by
  iintro #Hr #Hc #Ho
  iunfold oldRevWhy at Ho
  icases Ho with ⟨-, %info, -, -, Hvt, -⟩
  icases Hvt with (#Hv | #Ht)
  · iapply readOff_verdict s E γr γa n hγa $$ Hr Hv
  · iexfalso
    iapply srvTLSId_false s
    isplitl []
    · iexact Ht
    · iexact Hc

/-- **`Range`'s reasons are impossible at an auth-off member** with its TLS fallback off. -/
theorem readOff_rangeWhy (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) (n : Nat)
    (tok : Option GoString) (o : OpFull) (err : GoInterface) :
    isServerReadM (GF := GF) false s E γr ⊢
      (srvCfgFieldAddr s go!"ClientCertAuthEnabled" ↦□ false : IProp GF) -∗
      rangeWhy s E.authMode n tok o err ={⊤}=∗ False := by
  iintro #Hr #Hc #Hw
  ihave %hon := isServerReadM_authOn false s E γr $$ Hr
  obtain ⟨γa, hγa⟩ := hon
  ihave #Hw' : rangeWhy s (.on γa) n tok o err $$ [Hw]
  · rw [← hγa]; iexact Hw
  iunfold rangeWhy at Hw'
  icases Hw' with (#Hq | ⟨%info, %e, -, #Hp⟩ | #Ho)
  · iapply readOff_reqSideWhy s E γr γa n tok err hγa $$ Hr Hq
  · iapply readOff_permWhy s E γr γa n tok err info _ _ _ hγa $$ Hr Hp
  · iapply readOff_oldRevWhy s E γr γa n tok err hγa $$ Hr Hc Ho

/-- **A read-only `Txn`'s reasons are impossible at an auth-off member** with its TLS fallback off. -/
theorem readOff_txnWhy (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) (n : Nat)
    (tok : Option GoString) (t : TxnModel) (err : GoInterface) :
    isServerReadM (GF := GF) false s E γr ⊢
      (srvCfgFieldAddr s go!"ClientCertAuthEnabled" ↦□ false : IProp GF) -∗
      txnWhy s E.authMode n tok t err ={⊤}=∗ False := by
  iintro #Hr #Hc #Hw
  ihave %hon := isServerReadM_authOn false s E γr $$ Hr
  obtain ⟨γa, hγa⟩ := hon
  ihave #Hw' : txnWhy s (.on γa) n tok t err $$ [Hw]
  · rw [← hγa]; iexact Hw
  iunfold txnWhy at Hw'
  icases Hw' with (#Hq | ⟨%info, %tw, %x, -, #Hp⟩ | #Ho)
  · iapply readOff_reqSideWhy s E γr γa n tok err hγa $$ Hr Hq
  · iapply readOff_permWhy s E γr γa n tok err info _ _ _ hγa $$ Hr Hp
  · iapply readOff_oldRevWhy s E γr γa n tok err hγa $$ Hr Hc Ho

/-- **A started member's auth store is the real one**: the `authStore` field `NewServer` wrote, which the
revocation's built part records. -/
theorem srvRevokeBuilt_authStore (s : Loc) (E : apply.AEnv GF) :
    srvRevokeBuilt (GF := GF) s E ⊢ ∃ stl : Loc, srvAuthStoreAddr s ↦□ auth.authIface stl := by
  iintro #H
  iunfold srvRevokeBuilt at H
  icases H with ⟨-, -, #Ha, -⟩
  iexact Ha

/-- **`IsAuthEnabled` answers `false` at an auth-off member** (as `srvRevokeCtx_withRoot`, from the read view
alone): the contract, at the reader resource `E.RD`, that `auth.authStore.WithRoot.spec` takes. -/
theorem readOff_isAuthEnabled (s stl : Loc) (E : apply.AEnv GF) (γr : ReadNames) :
    isServerReadM (GF := GF) false s E γr ∗ srvAuthStoreAddr s ↦□ auth.authIface stl ⊢
      □ ({{ E.RD }} (App (Val (stl @!! go.GoType.PointerType
            go_etcd_io.etcd.server.v3.auth.authStore.ty @!! go!"IsAuthEnabled")) (Val #()))
          {{ (b : Bool), RET #b; E.RD ∗ auth.enabledVerdict .off b }}) := by
  iintro ⟨#Hr, #Hauf⟩
  ihave %hon := isServerReadM_authOn false s E γr $$ Hr
  obtain ⟨γa, hγa⟩ := hon
  ihave ⟨%st, #Hst, #HAS⟩ : ∃ st : GoInterface, srvAuthStoreAddr s ↦□ st ∗
      apply.isAuthStore st E.Pk E.f E.BkTie E.RD E.authMode E.RW $$ []
  · iunfold isServerReadM at Hr
    icases Hr with ⟨%vr, Hr⟩
    iunfold srvReadFieldsAtM at Hr
    icases Hr with ⟨-, -, -, -, -, -, -, #Has, #Hast, -⟩
    iexists vr.auth; iframe Has Hast
  icombine Hauf Hst gives %e0
  subst e0
  ihave #HEn := apply.isAuthStore_isAuthEnabled $$ HAS
  iintro !> %Φ !> HRD HΦ
  iapply wp_fupd
  iapply HEn $$ [HRD] [HΦ]
  · iexact HRD
  inext
  iintro %b ⟨HRD, #Hv⟩
  ihave #Hv' : auth.enabledVerdict (.on γa) b $$ [Hv]
  · rw [← hγa]; iexact Hv
  iunfold auth.enabledVerdict at Hv'
  icases Hv' with ⟨%i, %sa, #Hsa, %hb⟩
  cases hen : sa.enabled with
  | true =>
    imod readOff_authStateAt s E γr γa i sa hγa hen $$ Hr Hsa with %hF
    exact hF.elim
  | false =>
    imodintro
    iapply HΦ
    iframe HRD
    iunfold auth.enabledVerdict
    ipureintro; rw [hb]; exact hen

end proofs

end v3rpc
end EtcdGrove
end Perennial
