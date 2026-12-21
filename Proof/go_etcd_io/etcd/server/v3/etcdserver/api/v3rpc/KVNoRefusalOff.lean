/-
**No refusal from `Range` and a read-only `Txn` at an auth-off member** (hServe kvNR, 2026-12-10;
proof-internal, no statement of the repository changes): the reason the server's specs give for a
failed read (`rangeWhyOut`, `txnWhyOut`) is, at a member whose store's auth is disabled
(`isServerReadM false`) and whose TLS fallback is off, never an auth refusal (each of `rangeWhy`'s and
`txnWhy`'s arms holds an enabled auth state, `authStateAt_disabled`, or the TLS fallback,
`srvTLSId_false`), so the error is one of the other families, each of which gives no refusal
(`nrErr`, `KVNoRefusal.lean`).

Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.KVNoRefusal
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RevokeCtx
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ReadWhy
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AuthReqDerive

@[expose] public section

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
variable [v3_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

local macro "mem_tac" : tactic =>
  `(tactic| repeat (first | exact List.Mem.head _ | apply List.Mem.tail))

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
  icases Hw' with (#Hq | ⟨%info, -, #Har⟩)
  · iapply readOff_reqSideWhy s E γr γa n tok err hγa $$ Hr Hq
  · iunfold auth.adminRefusalFrom at Har
    icases Har with ⟨⟨%i, %sf, #Hsf, %hsf⟩, -⟩
    iapply readOff_authStateAt s E γr γa i sf hγa hsf.2 $$ Hr Hsf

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

/-- **`ctxErrorfAt pre`'s error** (the head of its wrap chain) gives no refusal, when no auth refusal
variable's message nor refusal's description starts with `pre`. -/
theorem nrErr_ctxErrorfAt (pre : GoString) (err : GoInterface)
    (h1 : ∀ d ∈ authRefusalMsgs, ¬ pre <+: d)
    (h2 : ∀ d ∈ go_etcd_io.etcd.cache.v3.refusalDescs, ¬ pre <+: d) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ⊢
      mvcc.ctxErrorfAt pre err -∗ nrErr err := by
  iintro #Pa #H
  iunfold mvcc.ctxErrorfAt at H
  icases H with ⟨%ps, %c, #Hch, -⟩
  rw [EtcdGrove.fmt.wrapChain_cons]
  icases Hch with ⟨%ii, %He, #Hw⟩
  subst He
  ihave #Hw' : EtcdGrove.fmt.errorfWrapIs ii GoInterface.nil pre ∨
      ∃ mid : GoInterface, EtcdGrove.fmt.errorfWrapIs ii mid pre $$ [Hw]
  · icases Hw with (#Hm | ⟨%mid, #Hg, -⟩)
    · ileft; iunfold EtcdGrove.fmt.errorfWrapIs; ileft; iexact Hm
    · iright; iexists mid; iunfold EtcdGrove.fmt.errorfWrapIs; iright; iexact Hg
  icases Hw' with (#Hf | ⟨%mid, #Hf⟩)
  · iapply nrErr_of_errorfWrap ii _ pre h1 h2 $$ Pa Hf
  · iapply nrErr_of_errorfWrap ii _ pre h1 h2 $$ Pa Hf

/-- **A failed `Range`'s error gives no refusal at an auth-off member** with its TLS fallback off
(`rangeWhyOut`: its reason is impossible there, `readOff_rangeWhy`; the other arms, `nrErr`'s
families). -/
theorem nrErr_rangeWhyOut_off [_root_.Perennial.context.Assumptions] (s : Loc) (E : apply.AEnv GF)
    (γr : ReadNames) (n : Nat) (tok : Option GoString) (o : OpFull) (err : GoInterface)
    (hne : err ≠ GoInterface.nil) :
    isPkgInit (PROP := IProp GF) pkg_id.context ⊢
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc -∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth -∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors -∗
      isServerReadM false s E γr -∗
      (srvCfgFieldAddr s go!"ClientCertAuthEnabled" ↦□ false : IProp GF) -∗
      rangeWhyOut s E.authMode n tok o err ={⊤}=∗ nrErr err := by
  iintro #Pc #Pm #Pa #Pe #Hr #Hc #Hw
  iunfold rangeWhyOut at Hw
  icases Hw with (#Hy | #Hrd | ⟨%ef, #Hf, %He⟩ | ⟨%ec, #Hcc, %He⟩ | #Hk | #Hce)
  rotate_right
  · ihave #Hrd : readErrIs (GF := GF) err $$ []
    · iunfold readErrIs; iright; ileft; iexact Hce
    imodintro
    iapply nrErr_readErrIs err hne $$ Pc Pa Pe Hrd
  · imod readOff_rangeWhy s E γr n tok o err $$ Hr Hc Hy with %hF
    exact hF.elim
  · imodintro
    iapply nrErr_readErrIs err hne $$ Pc Pa Pe Hrd
  · subst He
    imodintro
    iapply nrErr_mvccVar _ $$ Pm Pa [Hf]
    ileft; iexact Hf
  · subst He
    imodintro
    iapply nrErr_mvccVar _ $$ Pm Pa [Hcc]
    iright; iexact Hcc
  · imodintro
    iapply nrErr_rangeKeysErr err $$ Pa Hk

/-- **`checkTxn`'s errors** (`txn.checkErrIs`) give no refusal: `lease`'s `ErrLeaseNotFound`,
`etcdserver/errors`' `ErrKeyNotFound` and mvcc's two, by their cells. -/
theorem nrErr_checkErrIs (err : GoInterface) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.lease ⊢
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc -∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth -∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors -∗
      txn.checkErrIs err -∗ nrErr err := by
  iintro #Pl #Pm #Pa #Pe #H
  iunfold txn.checkErrIs at H
  icases H with (#Hl | #Hk | ⟨%ef, #Hf, %He⟩ | ⟨%ec, #Hcc, %He⟩)
  · iunfold txn.errVarIs at Hl
    icases Hl with ⟨%e, #Hx, %He⟩
    subst He
    ihave Hli : (go_etcd_io.etcd.server.v3.lease.leaseInit : IProp GF) $$ []
    · iapply isPkgInit_access $$ Pl
    icases Hli with ⟨-, -, -, -, -, -, -, #HLC, -⟩
    iapply nrErr_of_errVarCell _ _ _ (by unfold authRefusalMsgs; decide)
      (by unfold go_etcd_io.etcd.cache.v3.refusalDescs; decide) $$ Pa HLC Hx
  · iunfold txn.errVarIs at Hk
    icases Hk with ⟨%e, #Hx, %He⟩
    subst He
    iapply nrErr_errorsVar _ go!"etcdserver: key not found" _
      (by unfold go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs; mem_tac)
      (by unfold authRefusalMsgs; decide) (by unfold go_etcd_io.etcd.cache.v3.refusalDescs; decide)
      $$ Pa Pe Hx
  · subst He
    iapply nrErr_mvccVar _ $$ Pm Pa [Hf]
    ileft; iexact Hf
  · subst He
    iapply nrErr_mvccVar _ $$ Pm Pa [Hcc]
    iright; iexact Hcc

/-- **A failed read-only `Txn`'s error gives no refusal at an auth-off member** with its TLS fallback
off (`txnWhyOut`: its reason is impossible there, `readOff_txnWhy`; the other arms, `nrErr`'s
families). -/
theorem nrErr_txnWhyOut_off [_root_.Perennial.context.Assumptions] (s : Loc) (E : apply.AEnv GF)
    (γr : ReadNames) (n : Nat) (tok : Option GoString) (t : TxnModel) (err : GoInterface)
    (hne : err ≠ GoInterface.nil) :
    isPkgInit (PROP := IProp GF) pkg_id.context ⊢
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.lease -∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc -∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth -∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors -∗
      isServerReadM false s E γr -∗
      (srvCfgFieldAddr s go!"ClientCertAuthEnabled" ↦□ false : IProp GF) -∗
      txnWhyOut s E.authMode n tok t err ={⊤}=∗ nrErr err := by
  iintro #Pc #Pl #Pm #Pa #Pe #Hr #Hc #Hw
  iunfold txnWhyOut at Hw
  icases Hw with (#Hy | #Hrd | #Hk | #Hx)
  · imod readOff_txnWhy s E γr n tok t err $$ Hr Hc Hy with %hF
    exact hF.elim
  · imodintro
    iapply nrErr_readErrIs err hne $$ Pc Pa Pe Hrd
  · imodintro
    iapply nrErr_checkErrIs err $$ Pl Pm Pa Pe Hk
  · imodintro
    iapply nrErr_ctxErrorfAt _ err
      (by unfold authRefusalMsgs; decide) (by unfold go_etcd_io.etcd.cache.v3.refusalDescs; decide)
      $$ Pa Hx

end proofs

end v3rpc
end EtcdGrove
end Perennial
