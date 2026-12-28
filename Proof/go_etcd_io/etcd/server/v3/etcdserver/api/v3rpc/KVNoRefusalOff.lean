/-
**No refusal from `Range` and a read-only `Txn` at an auth-off member** (hServe kvNR, 2026-12-10;
proof-internal, no statement of the repository changes): the reason the server's specs give for a
failed read (`rangeWhyOut`, `txnWhyOut`) is, at a member whose store's auth is disabled
(`isServerReadM false`) and whose TLS fallback is off, never an auth refusal (each of `rangeWhy`'s and
`txnWhy`'s arms holds an enabled auth state, `authStateAt_disabled`, or the TLS fallback,
`srvTLSId_false`: the `readOff_*` lemmas, `ReadOffWhy.lean`), so the error is one of the other families, each of which gives no refusal
(`nrErr`, `KVNoRefusal.lean`).

Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.KVNoRefusal
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ReadOffWhy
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

/-- **`ctxErrorfAt pre`'s error** (the head of its wrap chain) gives no refusal, when no auth refusal
variable's message nor refusal's description starts with `pre`. -/
theorem nrErr_ctxErrorfAt (pre : GoString) (err : GoInterface)
    (h1 : ∀ d ∈ authRefusalMsgs, ¬ pre <+: d)
    (h2 : ∀ d ∈ nrDescs, ¬ pre <+: d) :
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
      (by unfold nrDescs go_etcd_io.etcd.cache.v3.noSpaceDesc go_etcd_io.etcd.cache.v3.refusalDescs; decide) $$ Pa HLC Hx
  · iunfold txn.errVarIs at Hk
    icases Hk with ⟨%e, #Hx, %He⟩
    subst He
    iapply nrErr_errorsVar _ go!"etcdserver: key not found" _
      (by unfold go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs; mem_tac)
      (by unfold authRefusalMsgs; decide) (by unfold nrDescs go_etcd_io.etcd.cache.v3.noSpaceDesc go_etcd_io.etcd.cache.v3.refusalDescs; decide)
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
      (by unfold authRefusalMsgs; decide) (by unfold nrDescs go_etcd_io.etcd.cache.v3.noSpaceDesc go_etcd_io.etcd.cache.v3.refusalDescs; decide)
      $$ Pa Hx

end proofs

end v3rpc
end EtcdGrove
end Perennial
