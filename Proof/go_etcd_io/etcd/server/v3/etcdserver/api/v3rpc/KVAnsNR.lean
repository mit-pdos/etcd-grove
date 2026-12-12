/-
**The server's answers with no refusal, for `Range` and `Txn`** (hServe kvNR, 2026-12-10;
proof-internal, no statement of the repository changes): `srvKVAnsNR`, the server's answers
`srvKVAnsM` with a failed `Range`'s and a failed `Txn`'s error rows giving no refusal (`nrErr`, a
`Txn`'s `nrErrL` at its pass-through hint) and their messages no refusal's description; the other rows
are `srvKVAnsM`'s. At an auth-off member with its TLS fallback off, `raftKV`'s `Range` and `Txn`
conjuncts hold at it (`kvRangeOk_of_serverNR`, `kvTxnOk_of_serverNR`: `kvRangeOk_of_serverM`'s and
`kvTxnOk_of_serverM`'s proofs, keeping the specs' reasons, `rangeWhyOut`/`txnWhyOut`, which
`KVNoRefusalOff.lean` turns into `nrErr`; a writing transaction's, `txnErrOkM`'s, by
`txnErrOkM_nrOff`: the apply's error no auth store's, `kvApplyErrAt` (hServe G3′, 2026-12-12), the
proposal's auth failure impossible with the flag never read `true`, `propFailIs`' reason (G2)).

Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.KVNoRefusalOff

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace v3rpc

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3 go_etcd_io.etcd.server.v3.etcdserver

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- **`err` gives no refusal, unless `togRPCError` was told `L`** (persistent; I-N, the serving
path's answers; hServe kvNR, 2026-12-12): `nrErr`'s two halves, the passed-through half only where
`togRPCError` may pass `err` through (`¬ L`, `grpcErrOut`'s first arm): protobuf's marshal errors, a
put's or writing transaction's hint `L`, are never passed through, and have no description a user reads
there. -/
def nrErrL (L : Prop) (err : GoInterface) : IProp GF :=
  iprop(notAuthKey err ∗ □ (ctxPassed err -∗ ⌜¬ L⌝ -∗ ∃ m : GoString,
    go_etcd_io.etcd.cache.v3.descIs err m ∗ ⌜m ∉ go_etcd_io.etcd.cache.v3.refusalDescs⌝))

instance nrErrL_persistent (L : Prop) (err : GoInterface) : Persistent (nrErrL (GF := GF) L err) := by
  unfold nrErrL; infer_instance

/-- **The server's answers with no refusal from `Range` or `Txn`** (I-N): `srvKVAnsM`'s, a failed
`Range`'s error giving no refusal (`nrErr`), a failed `Txn`'s at its pass-through hint (`nrErrL`), its
message no refusal's description. -/
def srvKVAnsNR (on : Bool) (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames)
    (wl : Option KVWl) (c : w64) (F : mvcc.Log) (d : KVDep GF) (n : Nat) (tok : Option GoString) :
    KVAns GF where
  call := (srvKVAnsM on s E ρ γr wl c F d n tok).call
  pre := (srvKVAnsM on s E ρ γr wl c F d n tok).pre
  ok := (srvKVAnsM on s E ρ γr wl c F d n tok).ok
  err q e := match q with
    | .range o => iprop((srvKVAnsM on s E ρ γr wl c F d n tok).err (.range o) e ∗ nrErr e)
    | .txn cs ts es => iprop((srvKVAnsM on s E ρ γr wl c F d n tok).err (.txn cs ts es) e ∗
        nrErrL ((srvKVAnsM on s E ρ γr wl c F d n tok).passL (.txn cs ts es) e) e)
    | q => (srvKVAnsM on s E ρ γr wl c F d n tok).err q e
  errP q m := match q with
    | .range o => (srvKVAnsM on s E ρ γr wl c F d n tok).errP (.range o) m ∧
        m ∉ go_etcd_io.etcd.cache.v3.refusalDescs
    | .txn cs ts es => (srvKVAnsM on s E ρ γr wl c F d n tok).errP (.txn cs ts es) m ∧
        m ∉ go_etcd_io.etcd.cache.v3.refusalDescs
    | q => (srvKVAnsM on s E ρ γr wl c F d n tok).errP q m
  passL := (srvKVAnsM on s E ρ γr wl c F d n tok).passL
  revR := (srvKVAnsM on s E ρ γr wl c F d n tok).revR


end defs

section proofs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [v3_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

local macro "mem_tac" : tactic =>
  `(tactic| repeat (first | exact List.Mem.head _ | apply List.Mem.tail))

/-- `nrErr_rangeWhyOut_off` at a mode `on` known to be off. -/
theorem nrErr_rangeWhyOut_offAt [_root_.Perennial.context.Assumptions] (on : Bool) (hon : on = false)
    (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) (n : Nat) (tok : Option GoString) (o : OpFull)
    (err : GoInterface) (hne : err ≠ GoInterface.nil) :
    isPkgInit (PROP := IProp GF) pkg_id.context ⊢
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc -∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth -∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors -∗
      isServerReadM on s E γr -∗
      (srvCfgFieldAddr s go!"ClientCertAuthEnabled" ↦□ false : IProp GF) -∗
      rangeWhyOut s E.authMode n tok o err ={⊤}=∗ nrErr err := by
  subst hon
  exact nrErr_rangeWhyOut_off s E γr n tok o err hne

/-- `nrErr_txnWhyOut_off` at a mode `on` known to be off. -/
theorem nrErr_txnWhyOut_offAt [_root_.Perennial.context.Assumptions] (on : Bool) (hon : on = false)
    (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) (n : Nat) (tok : Option GoString) (t : TxnModel)
    (err : GoInterface) (hne : err ≠ GoInterface.nil) :
    isPkgInit (PROP := IProp GF) pkg_id.context ⊢
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.lease -∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc -∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth -∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors -∗
      isServerReadM on s E γr -∗
      (srvCfgFieldAddr s go!"ClientCertAuthEnabled" ↦□ false : IProp GF) -∗
      txnWhyOut s E.authMode n tok t err ={⊤}=∗ nrErr err := by
  subst hon
  exact nrErr_txnWhyOut_off s E γr n tok t err hne

/-- **An auth variable's `Error()`** returns a message of `auth.authErrTexts` (its cell). -/
theorem errMsgP_of_authErrVarIsP (P : GoString → Prop)
    (hP : ∀ m ∈ go_etcd_io.etcd.server.v3.auth.authErrTexts, P m) (err : GoInterface)
    (hne : err ≠ GoInterface.nil) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ⊢
      authErrVarIs err -∗ errMsgP err P := by
  iintro #Pa #Hau
  iunfold authErrVarIs at Hau
  icases Hau with (%Hn | ⟨%g, %e, %Hg, #Hge, %He⟩)
  · exact absurd Hn hne
  subst He
  obtain ⟨⟨g', m⟩, hmem, rfl⟩ := List.mem_map.1 (authErrVarNames_sub Hg.1)
  ihave Ha : (go_etcd_io.etcd.server.v3.auth.authInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Pa
  icases Ha with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, #HAC⟩
  ihave #Hcell := EtcdGrove.errVarCells_mem hmem $$ HAC
  ihave #Hnv := errorsNewVar_of_errVarCell _ _ $$ Hcell
  have ht : m ∈ go_etcd_io.etcd.server.v3.auth.authErrTexts := by
    rw [← go_etcd_io.etcd.server.v3.auth.authErrMsgs_snd]
    exact List.mem_map_of_mem (f := Prod.snd) hmem
  iapply errMsgP_of_newVar _ _ _ (hP m ht) $$ Hnv Hge

/-- **A failed `Range`'s message** (`rangeErrOut`) is `rangeErrMsgOk` and no refusal's description
(`errMsgP_of_rangeErrOut`'s cases, at the stronger property). -/
theorem errMsgP_of_rangeErrOutNR (E : apply.AEnv GF) (γr : ReadNames) (c : w64)
    (F : mvcc.Log) (o : OpFull) (Q : List EntryModel → IProp GF) (err : GoInterface)
    (hne : err ≠ GoInterface.nil) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc ⊢
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth -∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors -∗
      rangeErrOut E γr c F o Q err -∗
      errMsgP err (fun m => rangeErrMsgOk m ∧ m ∉ go_etcd_io.etcd.cache.v3.refusalDescs) := by
  iintro #Pm #Pa #Pe #H
  ihave Hm : (go_etcd_io.etcd.server.v3.storage.mvcc.mvccInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Pm
  ihave Hei : (go_etcd_io.etcd.server.v3.etcdserver.errors.errorsInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Pe
  icases Hei with ⟨-, #Hev, -⟩
  iunfold rangeErrOut at H
  icases H with (⟨%ef, #Hf, %He, -⟩ | ⟨%ec, #Hc, %He, -⟩ | #Hau | #Hrd | #Hk)
  · subst He
    icases Hm with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, #HNF, -⟩
    iapply errMsgP_of_newVar _ _ _
      (by unfold rangeErrMsgOk go_etcd_io.etcd.cache.v3.refusalDescs; decide) $$ HNF Hf
  · subst He
    icases Hm with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, #HNC, -⟩
    iapply errMsgP_of_newVar _ _ _
      (by unfold rangeErrMsgOk go_etcd_io.etcd.cache.v3.refusalDescs; decide) $$ HNC Hc
  · iapply errMsgP_of_authErrVarIsP _
      (by unfold go_etcd_io.etcd.server.v3.auth.authErrTexts rangeErrMsgOk
            go_etcd_io.etcd.cache.v3.refusalDescs; decide) err hne $$ Pa Hau
  · iunfold readErrIs at Hrd
    icases Hrd with (%Hn | #Hc | #Hs | #Hl | #Ht)
    · exact absurd Hn hne
    · iapply errMsgP_of_isCtxErr _
        (by unfold rangeErrMsgOk go_etcd_io.etcd.cache.v3.refusalDescs; decide) $$ Hc
    · ihave #Hnv := EtcdGrove.errorsNewVars_mem
        (X := go_etcd_io.etcd.server.v3.etcdserver.errors.ErrStopped) (m := go!"etcdserver: server stopped")
        (by unfold go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs; mem_tac) $$ Hev
      iapply errMsgP_of_newVar _ _ _
        (by unfold rangeErrMsgOk go_etcd_io.etcd.cache.v3.refusalDescs; decide) $$ Hnv Hs
    · ihave #Hnv := EtcdGrove.errorsNewVars_mem
        (X := go_etcd_io.etcd.server.v3.etcdserver.errors.ErrLeaderChanged) (m := go!"etcdserver: leader changed")
        (by unfold go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs; mem_tac) $$ Hev
      iapply errMsgP_of_newVar _ _ _
        (by unfold rangeErrMsgOk go_etcd_io.etcd.cache.v3.refusalDescs; decide) $$ Hnv Hl
    · ihave #Hnv := EtcdGrove.errorsNewVars_mem
        (X := go_etcd_io.etcd.server.v3.etcdserver.errors.ErrTimeout) (m := go!"etcdserver: request timed out")
        (by unfold go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs; mem_tac) $$ Hev
      iapply errMsgP_of_newVar _ _ _
        (by unfold rangeErrMsgOk go_etcd_io.etcd.cache.v3.refusalDescs; decide) $$ Hnv Ht
  · iunfold mvcc.rangeKeysErr at Hk
    icases Hk with ⟨-, -, %ii, %s, %He, #HE⟩
    iunfold errMsgP
    iexists ii
    isplitr
    · ipureintro; exact He
    iintro %Φ !> - HΦ
    iapply HE
    inext
    iapply HΦ
    ipureintro
    exact ⟨rangeErrMsgOk_of_prefix _ _
      (by unfold go_etcd_io.etcd.cache.v3.futureRevDesc; decide)
      (by unfold go_etcd_io.etcd.cache.v3.compactedDesc; decide)
      (by unfold go_etcd_io.etcd.cache.v3.kvRefusalDescs go_etcd_io.etcd.cache.v3.keyNotFoundDesc go_etcd_io.etcd.cache.v3.dupKeyDesc go_etcd_io.etcd.cache.v3.tooManyOpsDesc; decide)
      (by unfold go_etcd_io.etcd.cache.v3.authNotEnabledDesc; decide),
      notMem_of_prefix _ _ _ (by unfold go_etcd_io.etcd.cache.v3.refusalDescs; decide)⟩

/-- **A failed read-only `Txn`'s message** (`txnRoErrIs`) is no KV refusal's nor refusal's
description, unless the error is a key of `togRPCError`'s map (`errMsgUnlisted_of_txnRoErrIs`'s cases,
at the stronger property). -/
theorem errMsgUnlisted_of_txnRoErrIsNR (err : GoInterface) (hne : err ≠ GoInterface.nil) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ⊢
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors -∗
      txnRoErrIs err -∗
      errMsgUnlisted err (fun m => m ∉ go_etcd_io.etcd.cache.v3.kvRefusalDescs ∧
        m ∉ go_etcd_io.etcd.cache.v3.refusalDescs) := by
  iintro #Pa #Pe #H
  ihave Hei : (go_etcd_io.etcd.server.v3.etcdserver.errors.errorsInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Pe
  icases Hei with ⟨-, #Hev, -⟩
  iunfold txnRoErrIs at H
  icases H with (#Hau | #Hrd | #Hc | #Hk)
  · iapply errMsgUnlisted_of_errMsgP
    iapply errMsgP_of_authErrVarIsP _
      (by unfold go_etcd_io.etcd.server.v3.auth.authErrTexts go_etcd_io.etcd.cache.v3.kvRefusalDescs
            go_etcd_io.etcd.cache.v3.keyNotFoundDesc go_etcd_io.etcd.cache.v3.dupKeyDesc
            go_etcd_io.etcd.cache.v3.tooManyOpsDesc go_etcd_io.etcd.cache.v3.refusalDescs; decide)
      err hne $$ Pa Hau
  · iapply errMsgUnlisted_of_errMsgP
    iunfold readErrIs at Hrd
    icases Hrd with (%Hn | #Hc | #Hs | #Hl | #Ht)
    · exact absurd Hn hne
    · iapply errMsgP_of_isCtxErr _ (by unfold go_etcd_io.etcd.cache.v3.kvRefusalDescs go_etcd_io.etcd.cache.v3.keyNotFoundDesc go_etcd_io.etcd.cache.v3.dupKeyDesc go_etcd_io.etcd.cache.v3.tooManyOpsDesc go_etcd_io.etcd.cache.v3.refusalDescs; decide) $$ Hc
    · ihave #Hnv := EtcdGrove.errorsNewVars_mem
        (X := go_etcd_io.etcd.server.v3.etcdserver.errors.ErrStopped) (m := go!"etcdserver: server stopped")
        (by unfold go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs; mem_tac) $$ Hev
      iapply errMsgP_of_newVar _ _ _ (by unfold go_etcd_io.etcd.cache.v3.kvRefusalDescs go_etcd_io.etcd.cache.v3.keyNotFoundDesc go_etcd_io.etcd.cache.v3.dupKeyDesc go_etcd_io.etcd.cache.v3.tooManyOpsDesc go_etcd_io.etcd.cache.v3.refusalDescs; decide) $$ Hnv Hs
    · ihave #Hnv := EtcdGrove.errorsNewVars_mem
        (X := go_etcd_io.etcd.server.v3.etcdserver.errors.ErrLeaderChanged) (m := go!"etcdserver: leader changed")
        (by unfold go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs; mem_tac) $$ Hev
      iapply errMsgP_of_newVar _ _ _ (by unfold go_etcd_io.etcd.cache.v3.kvRefusalDescs go_etcd_io.etcd.cache.v3.keyNotFoundDesc go_etcd_io.etcd.cache.v3.dupKeyDesc go_etcd_io.etcd.cache.v3.tooManyOpsDesc go_etcd_io.etcd.cache.v3.refusalDescs; decide) $$ Hnv Hl
    · ihave #Hnv := EtcdGrove.errorsNewVars_mem
        (X := go_etcd_io.etcd.server.v3.etcdserver.errors.ErrTimeout) (m := go!"etcdserver: request timed out")
        (by unfold go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs; mem_tac) $$ Hev
      iapply errMsgP_of_newVar _ _ _ (by unfold go_etcd_io.etcd.cache.v3.kvRefusalDescs go_etcd_io.etcd.cache.v3.keyNotFoundDesc go_etcd_io.etcd.cache.v3.dupKeyDesc go_etcd_io.etcd.cache.v3.tooManyOpsDesc go_etcd_io.etcd.cache.v3.refusalDescs; decide) $$ Hnv Ht
  · iunfold txn.checkRoErrIs at Hc
    icases Hc with (⟨%ef, #Hf, %He⟩ | ⟨%ec, #Hcc, %He⟩)
    · rw [He]
      iapply errMsgUnlisted_of_listed go_etcd_io.etcd.server.v3.storage.mvcc.ErrFutureRev _ _
        (by simp [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.grpcErrKeyGlobals]) $$ Hf
    · rw [He]
      iapply errMsgUnlisted_of_listed go_etcd_io.etcd.server.v3.storage.mvcc.ErrCompacted _ _
        (by simp [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.grpcErrKeyGlobals]) $$ Hcc
  · iapply errMsgUnlisted_of_errMsgP
    iunfold txn.txnRangeErr at Hk
    icases Hk with ⟨-, -, %ii, %s, %He, #HE⟩
    iunfold errMsgP
    iexists ii
    isplitr
    · ipureintro; exact He
    iintro %Φ !> - HΦ
    iapply HE
    inext
    iapply HΦ
    ipureintro
    exact ⟨notMem_of_prefix _ _ _ (by unfold go_etcd_io.etcd.cache.v3.kvRefusalDescs go_etcd_io.etcd.cache.v3.keyNotFoundDesc go_etcd_io.etcd.cache.v3.dupKeyDesc go_etcd_io.etcd.cache.v3.tooManyOpsDesc; decide),
      notMem_of_prefix _ _ _ (by unfold go_etcd_io.etcd.cache.v3.refusalDescs; decide)⟩

/-! ### A writing `Txn`'s error at an auth-off member (hServe kvNR, 2026-12-12) -/

local macro "p2_tac" : tactic => `(tactic| ((try unfold go_etcd_io.etcd.cache.v3.kvRefusalDescs go_etcd_io.etcd.cache.v3.keyNotFoundDesc go_etcd_io.etcd.cache.v3.dupKeyDesc go_etcd_io.etcd.cache.v3.tooManyOpsDesc); (try unfold go_etcd_io.etcd.cache.v3.refusalDescs); decide))

/-- `nrErr` is `nrErrL` at every hint. -/
theorem nrErrL_of_nrErr (L : Prop) (err : GoInterface) : nrErr (GF := GF) err ⊢ nrErrL L err := by
  iintro #H
  iunfold nrErr at H
  icases H with ⟨#Hk, #Hd⟩
  iunfold nrErrL
  iframe Hk
  iintro !> - -
  iexact Hd

/-- `nrErrL` is monotone in its hint. -/
theorem nrErrL_mono (L L' : Prop) (h : L → L') (err : GoInterface) :
    nrErrL (GF := GF) L err ⊢ nrErrL L' err := by
  iintro #H
  iunfold nrErrL at H
  icases H with ⟨#Hk, #Hd⟩
  iunfold nrErrL
  iframe Hk
  iintro !> #Hc %hn
  iapply Hd $$ Hc %(fun hl => hn (h hl))

/-- **What `togRPCError` made of an error giving no refusal at its hint `L`** has no refusal's
description (`grpcErrOut_notDescIn`'s cases; the pass-through arm comes with `¬ L`). -/
theorem grpcErrOut_nrL (P : GoString → Prop)
    (hP : ∀ m, P m → m ∉ go_etcd_io.etcd.cache.v3.refusalDescs) (e err : GoInterface) (L : Prop)
    (hne : err ≠ GoInterface.nil) :
    grpcErrOut (GF := GF) P e err L ⊢ nrErrL L e -∗
      go_etcd_io.etcd.cache.v3.notDescIn go_etcd_io.etcd.cache.v3.refusalDescs err := by
  iintro #G #Hn
  iunfold nrErrL at Hn
  icases Hn with ⟨#Hna, #Hct⟩
  iunfold grpcErrOut at G
  icases G with ⟨%mp, %M, %kf, %kc, %ka, -, -, -, -, #HM, -, -, #Hbr⟩
  iunfold go_etcd_io.etcd.cache.v3.notDescIn
  isplitr
  · ipureintro; exact hne
  icases Hbr with (⟨%Hee, #Hcp, %HnL⟩ | %Hmap | ⟨-, %mfb, #Dfb, %Hfb⟩)
  · subst Hee
    iapply Hct $$ Hcp %HnL
  · ihave ⟨%mv, #Dv, Hr⟩ := go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.grpcErrMapOk_refusal $$ HM %Hmap
    iexists mv
    iframe Dv
    icases Hr with (%Hr | ⟨%X, %HX, #Hk⟩)
    · ipureintro; exact Hr
    · iunfold notAuthKey at Hna
      ihave %Hne := Hna $$ %X %e %HX Hk
      exact absurd rfl Hne
  · iexists mfb
    iframe Dfb
    ipureintro; exact hP _ Hfb

/-- **An `etcdserver/errors` variable's error**, of a message no auth refusal variable's, no refusal's
and no KV refusal's, gives no refusal and has that message. -/
theorem nrU_errVarIs (X m : GoString) (err : GoInterface)
    (hmem : (X, m) ∈ go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs)
    (h1 : m ∉ authRefusalMsgs) (h2 : m ∉ go_etcd_io.etcd.cache.v3.refusalDescs)
    (h3 : m ∉ go_etcd_io.etcd.cache.v3.kvRefusalDescs) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ⊢
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors -∗
      txn.errVarIs X err -∗
      nrErr err ∗ errMsgUnlisted err (fun m => m ∉ go_etcd_io.etcd.cache.v3.kvRefusalDescs ∧
        m ∉ go_etcd_io.etcd.cache.v3.refusalDescs) := by
  iintro #Pa #Pe #H
  iunfold txn.errVarIs at H
  icases H with ⟨%e, #Hx, %He⟩
  rw [He]
  isplitl []
  · iapply nrErr_errorsVar X m _ hmem h1 h2 $$ Pa Pe Hx
  ihave Hei : (go_etcd_io.etcd.server.v3.etcdserver.errors.errorsInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Pe
  icases Hei with ⟨-, #Hev, -⟩
  ihave #Hnv := EtcdGrove.errorsNewVars_mem hmem $$ Hev
  iapply errMsgUnlisted_of_errMsgP
  iapply errMsgP_of_newVar _ _ _ ⟨h3, h2⟩ $$ Hnv Hx

/-- A protobuf marshal error is an interface value of another type than `*errors.errorString`. -/
theorem marshal_okTy (err : GoInterface) (h : proto.marshalErrIs err) :
    ∃ ei : GoInterfaceOk, err = GoInterface.ok ei ∧
      ei.ty ≠ go.GoType.PointerType _root_.Perennial.errors.errorString.ty := by
  rcases h with h | ⟨t, l, h, ht⟩
  · simp only [interface.mkOk] at h
    refine ⟨_, h, ?_⟩
    unfold google_golang_org.protobuf.internal.impl.errInvalidUTF8.ty
    intro h'; cases h'
  · simp only [interface.mkOk] at h
    refine ⟨_, h, ?_⟩
    intro h'; injection h' with h'; exact ht h'

/-- **A KV write's apply error at an auth-off member** (`kvApplyErrIs`) gives no refusal and has a
message no KV refusal's nor refusal's, unless a map key (all of them are). -/
theorem nrU_kvApplyErrIs (err : GoInterface) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.lease ⊢
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc -∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth -∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors -∗
      kvApplyErrIs err -∗
      nrErr err ∗ errMsgUnlisted err (fun m => m ∉ go_etcd_io.etcd.cache.v3.kvRefusalDescs ∧
        m ∉ go_etcd_io.etcd.cache.v3.refusalDescs) := by
  iintro #Pl #Pm #Pa #Pe #H
  iunfold kvApplyErrIs at H
  icases H with (#Hc | #Hn | #Hk)
  · iapply nrU_errVarIs _ go!"etcdserver: corrupt cluster" err
      (by unfold go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs; mem_tac)
      (by unfold authRefusalMsgs; decide) (by p2_tac) (by p2_tac) $$ Pa Pe Hc
  · iapply nrU_errVarIs _ go!"etcdserver: no space" err
      (by unfold go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs; mem_tac)
      (by unfold authRefusalMsgs; decide) (by p2_tac) (by p2_tac) $$ Pa Pe Hn
  · isplitl []
    · iapply nrErr_checkErrIs err $$ Pl Pm Pa Pe Hk
    iunfold txn.checkErrIs at Hk
    icases Hk with (#Hl | #Hk | ⟨%ef, #Hf, %He⟩ | ⟨%ec, #Hcc, %He⟩)
    · iunfold txn.errVarIs at Hl
      icases Hl with ⟨%e, #Hx, %He⟩
      rw [He]
      iapply errMsgUnlisted_of_listed go_etcd_io.etcd.server.v3.lease.ErrLeaseNotFound _ _
        (by simp [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.grpcErrKeyGlobals]) $$ Hx
    · iunfold txn.errVarIs at Hk
      icases Hk with ⟨%e, #Hx, %He⟩
      rw [He]
      iapply errMsgUnlisted_of_listed go_etcd_io.etcd.server.v3.etcdserver.errors.ErrKeyNotFound _ _
        (by simp [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.grpcErrKeyGlobals]) $$ Hx
    · rw [He]
      iapply errMsgUnlisted_of_listed go_etcd_io.etcd.server.v3.storage.mvcc.ErrFutureRev _ _
        (by simp [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.grpcErrKeyGlobals]) $$ Hf
    · rw [He]
      iapply errMsgUnlisted_of_listed go_etcd_io.etcd.server.v3.storage.mvcc.ErrCompacted _ _
        (by simp [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.grpcErrKeyGlobals]) $$ Hcc

/-- **A proposal's failure at an auth-off member** (`propFailIs` in the environment's mode) gives no
refusal but at the marshal hint, and has a message no KV refusal's nor refusal's: the auth store's
failure needs the flag read `true` (G2's reason), which the read view refutes (`readOff_verdict`). -/
theorem nrU_propFailIs_off [_root_.Perennial.context.Assumptions] (s : Loc) (E : apply.AEnv GF)
    (ρ : ReqNames) (γr : ReadNames) (err : GoInterface) (hne : err ≠ GoInterface.nil) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3 ⊢
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth -∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors -∗
      isPkgInit (PROP := IProp GF) pkg_id.context -∗
      isServerReqM false s E ρ -∗ isServerReadM false s E γr -∗
      propFailIs E.authMode err ={⊤}=∗
      nrErrL (proto.marshalErrIs err) err ∗
        errMsgUnlisted err (fun m => m ∉ go_etcd_io.etcd.cache.v3.kvRefusalDescs ∧
          m ∉ go_etcd_io.etcd.cache.v3.refusalDescs) := by
  iintro #Pr #Pa #Pe #Pc #Hsrv #Hsrd #H
  iunfold propFailIs at H
  icases H with (#H | ⟨#Hau, #Hwhy⟩ | #H | #H | #H | #H | #H)
  · ihave ⟨#Hn, #Hu⟩ := nrU_errVarIs _ go!"etcdserver: too many requests" err
      (by unfold go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs; mem_tac)
      (by unfold authRefusalMsgs; decide) (by p2_tac) (by p2_tac) $$ Pa Pe H
    imodintro; iframe Hu; iapply nrErrL_of_nrErr $$ Hn
  · iunfold isServerReqM at Hsrv
    icases Hsrv with ⟨-, ⟨-, %Hon⟩, -⟩
    ihave ⟨%n, #Hv⟩ := Hwhy $$ %Hon
    ihave %Hγ := isServerReadM_authOn false s E γr $$ Hsrd
    obtain ⟨γa, hγa⟩ := Hγ
    ihave #Hv' : auth.enabledVerdictFrom (.on γa) n true $$ [Hv]
    · rw [← hγa]; iexact Hv
    imod (readOff_verdict s E γr γa n hγa) $$ Hsrd Hv' with HF
    iexfalso; iexact HF
  · iunfold marshalErrIs at H
    icases H with ⟨-, -, %hM, #HmP⟩
    obtain ⟨ei, rfl, hty⟩ := marshal_okTy err hM
    imodintro
    isplitl []
    · iunfold nrErrL
      isplitl []
      · iapply notAuthKey_of_ty ei hty $$ Pa
      iintro !> - %hn
      exact absurd hM hn
    iapply errMsgUnlisted_of_errMsgP
    iapply errMsgP_mono _ _ _ ?_ $$ HmP
    intro m hm
    rcases hm with rfl | ⟨s, rfl⟩
    · exact ⟨by p2_tac, by p2_tac⟩
    · exact ⟨notMem_of_prefix _ _ _ (by p2_tac), notMem_of_prefix _ _ _ (by p2_tac)⟩
  · ihave ⟨#Hn, #Hu⟩ := nrU_errVarIs _ go!"etcdserver: request is too large" err
      (by unfold go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs; mem_tac)
      (by unfold authRefusalMsgs; decide) (by p2_tac) (by p2_tac) $$ Pa Pe H
    imodintro; iframe Hu; iapply nrErrL_of_nrErr $$ Hn
  · iunfold raftPropErrIs at H
    icases H with (%Hn | #Hs | #Hd | #Hc)
    · exact absurd Hn hne
    · ihave ⟨#CS, -⟩ := raftPropErrCells $$ Pr
      imodintro
      isplitl []
      · iapply nrErrL_of_nrErr
        iapply nrErr_of_errVarCell _ _ err (by unfold authRefusalMsgs; decide) (by p2_tac) $$ Pa CS Hs
      ihave #Hnv := errorsNewVar_of_errVarCell _ _ $$ CS
      iapply errMsgUnlisted_of_errMsgP
      iapply errMsgP_of_newVar _ _ _ ⟨by p2_tac, by p2_tac⟩ $$ Hnv Hs
    · ihave ⟨-, #CD⟩ := raftPropErrCells $$ Pr
      imodintro
      isplitl []
      · iapply nrErrL_of_nrErr
        iapply nrErr_of_errVarCell _ _ err (by unfold authRefusalMsgs; decide) (by p2_tac) $$ Pa CD Hd
      ihave #Hnv := errorsNewVar_of_errVarCell _ _ $$ CD
      iapply errMsgUnlisted_of_errMsgP
      iapply errMsgP_of_newVar _ _ _ ⟨by p2_tac, by p2_tac⟩ $$ Hnv Hd
    · imodintro
      isplitl []
      · iapply nrErrL_of_nrErr
        ihave #Hc' := Hc
        iunfold context.isCtxErr at Hc'
        icases Hc' with (⟨#HcV, -⟩ | ⟨#HdV, -⟩)
        · iapply nrErr_ctxVar err $$ Pc Pa [HcV]; ileft; iexact HcV
        · iapply nrErr_ctxVar err $$ Pc Pa [HdV]; iright; iexact HdV
      iapply errMsgUnlisted_of_errMsgP
      iapply errMsgP_of_isCtxErr _ ⟨⟨by p2_tac, by p2_tac⟩, ⟨by p2_tac, by p2_tac⟩⟩ $$ Hc
  · iunfold ctxPropErrIs at H
    icases H with (#H | #H | #H | #H)
    · ihave ⟨#Hn, #Hu⟩ := nrU_errVarIs _ go!"etcdserver: request cancelled" err
        (by unfold go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs; mem_tac)
        (by unfold authRefusalMsgs; decide) (by p2_tac) (by p2_tac) $$ Pa Pe H
      imodintro; iframe Hu; iapply nrErrL_of_nrErr $$ Hn
    · ihave ⟨#Hn, #Hu⟩ := nrU_errVarIs _ go!"etcdserver: request timed out" err
        (by unfold go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs; mem_tac)
        (by unfold authRefusalMsgs; decide) (by p2_tac) (by p2_tac) $$ Pa Pe H
      imodintro; iframe Hu; iapply nrErrL_of_nrErr $$ Hn
    · ihave ⟨#Hn, #Hu⟩ := nrU_errVarIs _
        go!"etcdserver: request timed out, possibly due to previous leader failure" err
        (by unfold go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs; mem_tac)
        (by unfold authRefusalMsgs; decide) (by p2_tac) (by p2_tac) $$ Pa Pe H
      imodintro; iframe Hu; iapply nrErrL_of_nrErr $$ Hn
    · ihave ⟨#Hn, #Hu⟩ := nrU_errVarIs _
        go!"etcdserver: request timed out, possibly due to connection lost" err
        (by unfold go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs; mem_tac)
        (by unfold authRefusalMsgs; decide) (by p2_tac) (by p2_tac) $$ Pa Pe H
      imodintro; iframe Hu; iapply nrErrL_of_nrErr $$ Hn
  · ihave ⟨#Hn, #Hu⟩ := nrU_errVarIs _ go!"etcdserver: server stopped" err
      (by unfold go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs; mem_tac)
      (by unfold authRefusalMsgs; decide) (by p2_tac) (by p2_tac) $$ Pa Pe H
    imodintro; iframe Hu; iapply nrErrL_of_nrErr $$ Hn

/-- Which error a writing transaction failed with, at the setting `false`: the apply's, one of
`kvApplyErrIs` (`kvApplyErrAt`), or the proposal's (`propFailIs`). -/
theorem txnErrOkM_why_off (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (tok : Option GoString)
    (F : mvcc.Log) (t : TxnModel) (Q : KVState → IProp GF) (err : GoInterface) :
    txnErrOkM (GF := GF) false s E ρ tok F t Q err ⊢ kvApplyErrIs err ∨ propFailIs E.authMode err := by
  unfold txnErrOkM
  iintro ⟨%tw, -, (⟨%hm, %rq', -, -, -, -, #Hk⟩ | ⟨-, #Hp, -⟩)⟩
  · ileft
    iunfold kvApplyErrAt at Hk
    iapply Hk; ipureintro; rfl
  · iright; iexact Hp

/-- **A writing transaction's error at an auth-off member gives no refusal** but at the marshal hint,
and its message is no KV refusal's nor refusal's (`nrU_kvApplyErrIs`, `nrU_propFailIs_off`); the
error outcome kept. -/
theorem txnErrOkM_nrOff [_root_.Perennial.context.Assumptions] (on : Bool) (hon : on = false)
    (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (tok : Option GoString)
    (F : mvcc.Log) (t : TxnModel) (Q : KVState → IProp GF) (err : GoInterface)
    (hne : err ≠ GoInterface.nil) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3 ⊢
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth -∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors -∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.lease -∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc -∗
      isPkgInit (PROP := IProp GF) pkg_id.context -∗
      isServerReqM on s E ρ -∗ isServerReadM on s E γr -∗
      txnErrOkM on s E ρ tok F t Q err ={⊤}=∗
      txnErrOkM on s E ρ tok F t Q err ∗ nrErrL (proto.marshalErrIs err) err ∗
        errMsgUnlisted err (fun m => m ∉ go_etcd_io.etcd.cache.v3.kvRefusalDescs ∧
          m ∉ go_etcd_io.etcd.cache.v3.refusalDescs) := by
  subst hon
  iintro #Pr #Pa #Pe #Pl #Pm #Pc #Hsrv #Hsrd H
  ihave ⟨H, #Hw⟩ := persistent_entails_left (txnErrOkM_why_off s E ρ tok F t Q err) $$ H
  iframe H
  icases Hw with (#Hk | #Hp)
  · ihave ⟨#Hn, #Hu⟩ := nrU_kvApplyErrIs err $$ Pl Pm Pa Pe Hk
    imodintro; iframe Hu; iapply nrErrL_of_nrErr $$ Hn
  · iapply nrU_propFailIs_off s E ρ γr err hne $$ Pr Pa Pe Pc Hsrv Hsrd Hp

/-- **`raftKV`'s `Range` conjunct in the server's auth mode, from `EtcdServer.Range.spec`** (in a
mode other than `.any`, with the store's range check as the server keeps it, `srvAuthLb`). -/
theorem kvRangeOk_of_serverNR [_root_.Perennial.context.Assumptions] (hRange : EtcdServer.Range.spec (GF := GF) (hG := hG))
    (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (wl : Option KVWl) (c : w64) (F : mvcc.Log)
    (d : KVDep GF) (n : Nat) (tok : Option GoString) (hau : ρ.kv.au = false) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ ⌜E.authMode ≠ .any⌝ ∗
        isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E γr ∗ srvAuthLb s E ∗
        (srvCfgFieldAddr s go!"ClientCertAuthEnabled" ↦□ false : IProp GF) ⊢
      kvRangeOk s (srvKVAnsNR ρ.kv.au s E ρ γr wl c F d n tok) := by
  iintro ⟨#Hpkg, %Hany, #Hsrv, #Hsrd, #Hlb, #Hcca⟩
  iunfold kvRangeOk
  iintro %ctx %r %o !> %Φ ⟨Hcall, #Hr, %Hok⟩ HΦ
  simp only [srvKVAnsNR, srvKVAnsM]
  icases Hcall with ⟨Hcall, Hrc, Hdep, #HF, #Hn, #HtokK, -⟩
  ihave #Hdep' := kvDep_of_depM ρ.kv.au s E ρ γr tok d $$ Hdep
  iunfold srvCall at Hcall
  icases Hcall with ⟨%ci, %cd, %Hci, #Hctx, #Hlib, #Hspan, #Hstc, #Hct, Hcred, Hlt⟩
  subst Hci
  iapply wp_fupd
  wp_apply hRange s E ρ γr c ci cd tok r o none false (rangeDepQM ρ.kv.au γr.kv d) F n Hany $$ [Hrc]
    as %resp %err ⟨Hrc, Hres⟩
  · iframe #; iframe Hrc
    isplitr
    · simp only [traceutil.ownTraceOpt]; itrivial
    ipureintro; exact validSortTarget_of_rangeCheck o Hok.1
  ihave #Hcore := srvKVCoreM_of_readM ρ.kv.au s E γr $$ Hsrd
  icases Hres with (⟨%Herr, #Hcls, Hok'⟩ | ⟨%Hre, #HaE, #HrO, #HwO⟩)
  · obtain ⟨rfl, Hrn⟩ := Herr
    iunfold rangeReadOkM at Hok'
    icases Hok' with ⟨%log, #Hcert, Hcok, #Hrcp, %Hlen, Hlin, HQl, #Hres, Hown, #Hrtc⟩
    imod depQ_leases_none ρ.kv.au o.base.serializable E γr log _ $$ Hcore HQl with HQl
    imodintro
    iapply HΦ
    iunfold kvAnswer
    ihave #Hres' := Hres
    icases Hres' with ⟨%crev, Hres'⟩
    iunfold txn.rangeResult at Hres'
    icases Hres' with (⟨-, %ef, -, %He⟩ | ⟨-, #He⟩ | ⟨-, %kvs, %more, #Hresp, -⟩ | ⟨-, %ec, -, %He⟩)
    · cases He
    · ihave %Hne := mvcc.rangeKeysErr_ne_nil _ $$ He
      exact absurd rfl Hne
    rotate_left
    · cases He
    iunfold txn.rangeResponseIs at Hresp
    icases Hresp with ⟨-, %h, %sl, %ps, #Hhf, %Hhn, #Hrev, -⟩
    ileft
    isplitr
    · ipureintro; exact ⟨rfl, Hrn⟩
    iexists h, W64 ((log.length : Int) - 1)
    ihave ⟨#Hhf2, Hw, Hri⟩ := hdr_of_own _ h _ (mvcc.api.mvccReaders E.γ 1)
      (w64_last_ne_zero log Hlen.2.1 Hlen.2.2.1) $$ [$Hown]
    · iframe #; ipureintro; exact Hhn
    iframe Hhf2 Hw Hri
    simp only
    iframe Hrc Hcred Hlt
    isplitl [Hcok Hlin HQl]
    · iunfold rangeAnsOkM
      iexists log
      iframe Hcert Hcok Hrcp Hres Hlin HQl Hrtc
      ipureintro; exact ⟨Hlen.1, Hlen.2.1, Hlen.2.2.1, rfl, Hlen.2.2.2⟩
    iintro %hon
    iunfold rangeAuthed
    icases Hcls with ⟨%info, %m, %Hm, #Hc, #Hib, #Hpb, #Hf⟩
    iexists info, m
    iframe Hc Hpb Hf
    isplitr
    · ipureintro; exact Hm
    rw [hon]
    iapply infoBoundM_tok $$ Hib
  · obtain ⟨rfl, Hne⟩ := Hre
    ihave #Pc : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
    · iPkgInit
    ihave #Pm : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc $$ []
    · iPkgInit
    ihave #Pa : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth $$ []
    · iPkgInit
    ihave #Pe : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors $$ []
    · iPkgInit
    imod nrErr_rangeWhyOut_offAt ρ.kv.au hau s E γr n tok o err Hne $$ Pc Pm Pa Pe Hsrd Hcca HwO with #HNR
    imodintro
    iapply HΦ
    iunfold kvAnswer
    iright
    isplitr
    · iapply srvErrIs_of_applyErrIs _ Hne $$ HaE
    isplitr
    · iintro !> %hF; exact False.elim hF
    isplitr
    · -- (k8s etcd3 7c-2 part 2, S5) the error's `Error()` has neither read error's description
      iapply errMsgUnlisted_of_errMsgP
      iapply errMsgP_of_rangeErrOutNR _ _ _ _ _ _ _ Hne $$ Pm Pa Pe HrO
    simp only
    iframe Hrc Hcred Hlt HrO HNR


/-- **`raftKV`'s `Txn` conjunct in the server's auth mode, from `EtcdServer.Txn.spec`** (as the
other conjuncts). -/
theorem kvTxnOk_of_serverNR [_root_.Perennial.context.Assumptions] (hTxn : EtcdServer.Txn.spec (GF := GF) (hG := hG))
    (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (wl : Option KVWl) (c : w64) (F : mvcc.Log)
    (d : KVDep GF) (n : Nat) (tok : Option GoString) (hau : ρ.kv.au = false) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ ⌜E.authMode ≠ .any⌝ ∗
        isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E γr ∗ srvAuthLb s E ∗
        (srvCfgFieldAddr s go!"ClientCertAuthEnabled" ↦□ false : IProp GF) ⊢
      kvTxnOk s (srvKVAnsNR ρ.kv.au s E ρ γr wl c F d n tok) := by
  iintro ⟨#Hpkg, %Hany, #Hsrv, #Hsrd, #Hlb, #Hcca⟩
  iunfold kvTxnOk
  iintro %ctx %r %cs %ts %es %n' !> %Φ ⟨Hcall, #Hr, %Hok⟩ HΦ
  obtain ⟨Hck, Hdp, HivT, HivE, Hin, Hro⟩ := Hok
  obtain ⟨ts', es', hts, hes, hm⟩ := txnModelOf_of_check Hck
  simp only [srvKVAnsNR, srvKVAnsM] at Hin ⊢
  simp only [kvDepPreML, kvDepPreL, kvLeaseOkML] at Hro
  obtain ⟨Hro, Hrw⟩ := Hro
  icases Hcall with ⟨Hcall, Hrc, Hdep, #HF, #Hn, #HtokK, #Hpin⟩
  iunfold srvCall at Hcall
  icases Hcall with ⟨%ci, %cd, %Hci, #Hctx, #Hlib, #Hspan, #Hstc, #Hct, Hcred, Hlt⟩
  subst Hci
  ihave #HrtU := txnReqIsU_txnRequestIsU r cs ts es ts' es' hts hes (txnCheck_wireOk _ _ _ _ Hck) $$ Hr
  ihave #Hrt := txn.txnRequestIsU_base r _ $$ HrtU
  generalize ht : ({ cmps := cs, thenOps := ts', elseOps := es' } : TxnModel) = t at hm ⊢
  have hg := txnGetsOk_of_check _ _ _ _ _ Hck hm Hin
  have hT := hTxn s E ρ γr wl c ci cd tok r t (opDepQ d) (rangeDepQM ρ.kv.au γr.kv d) none false F n
  cases hro : txn.txnReadonly t
  · -- a writing transaction: through raft, as `Put`
    have hdp' : (∃ Q, d = .op1 (.txn t) Q) ∧
        (txn.txnPlain t ∨ (ρ.kv.au = false ∧ txn.txnPlainK t) ∨ (ρ.kv.lm = .revocable ∧ txnPlainL t)) ∧
        ReqOp.siblingSafeL ts ∧ ReqOp.siblingSafeL es ∧ txn.OpsNoCut t.thenOps ∧
        txn.OpsNoCut t.elseOps := by
      rcases Hro t hm with ⟨h, -⟩ | h
      · rw [hro] at h; cases h
      · exact h
    obtain ⟨hq, hpl, hsT, hsE, hnT, hnE⟩ := hdp'
    have hsh : txn.txnShape t := by
      subst ht
      exact txnShape_of_check n' cs ts es ts' es' hts hes Hck HivT HivE
        ⟨hsT, hsE⟩ (hpl.elim (txn.txnLeased_of_plain _) (fun h => h.elim (fun h => txn.txnLeased_of_plainK _ h.2)
          (fun h => h.2.1))) ⟨hnT, hnE⟩
    have hkn : txn.txnKeysNodup t := by
      subst ht
      exact txnKeysNodup_of_check n' cs ts es ts' es' hts hes Hck HivT HivE ⟨hsT, hsE⟩
    ihave Hdep := txnPermitM_of_dep ρ.kv.au s E ρ γr tok d t
      (hdrBoundM ρ.kv.au s E tok)
      (fun h hm => by rw [h]; exact hdrBoundM_tok s E _ hm)
      ⟨hq, hpl⟩ ⟨hsh, hkn⟩ $$ Hdep
    simp only [hro, Bool.false_eq_true, ↓reduceIte] at hT
    iapply wp_fupd
    wp_apply hT $$ [Hlt Hcred Hrc Hdep] as %resp %err ⟨Hlt, Hrc, Hres⟩
    · iframe #; iframe Hlt Hcred Hrc Hdep
      isplitr
      · simp only [traceutil.ownTraceOpt]; itrivial
      ipureintro; exact ⟨fun h => h.elim, fun _ => Hdp t hm, Hrw t hm hro⟩
    icases Hres with (⟨%Herr, Hok', #Hgate⟩ | ⟨%Hre, #HaE, Hfail⟩)
    · imodintro
      iapply HΦ
      iunfold kvAnswer
      obtain ⟨rfl, Hrn⟩ := Herr
      iunfold txnAppliedOk at Hok'
      simp only [apply.txnOutcomeIs, apply.noSpaceErrIs, Bool.false_eq_true, ↓reduceIte]
      icases Hok' with ⟨%tw, %hm', %rq', %t', %x, %x', %l, %skip, %Hst, ⟨#Hout, %Hnil⟩, Hhdr, #Hrtc, #Hcert, HMint, #Hwit,
        Hcok, Hrcpt, %Hwf, ⟨%ltq, %Hltq, HQv⟩⟩
      -- (auth-lease S3b D7) the transaction's lease liveness, carried to the handler's answer
      -- (2026-12-09, `txn.Commit.spec`'s `PathsLeaseOk`)
      ihave HQv : iprop(∃ lt : LeaseTable, ⌜(ρ.kv.lm = .none → lt = []) ∧
          (l ≠ x.log → txn.PathsLeaseOk (mvcc.stateAfter x.log) lt.ids
            (t'.branch (txn.txnOk (mvcc.stateAfter x.log) t')))⌝ ∗ opDepQ d (kvStateOf x.log lt)) $$ [HQv]
      · iexists ltq; iframe HQv; ipureintro; exact Hltq
      ihave #Hresp := Hout
      iunfold txn.txnResponseIs at Hresp
      icases Hresp with ⟨-, #Hf⟩
      iunfold txn.txnRespFieldsIs at Hf
      icases Hf with ⟨%h, #Hhf, %Hhn, #Hrev, -⟩
      iunfold apply.appliedHdr at Hhdr
      icases Hhdr with ⟨Hown, %Hlen⟩
      ileft
      isplitr
      · ipureintro; exact ⟨by first | rfl | trivial, Hrn⟩
      iexists h, W64 (mvcc.writeRev x.log
        (txn.srvRunTxn (W64 (x.log.length : Int)) (mvcc.stateAfter x.log) t').2.1 : Int)
      ihave ⟨#Hhf2, Hw, Hri⟩ := hdr_of_own _ h _ (mvcc.api.mvccReaders E.γ 1)
        (writeRev_ne_zero _ _ Hlen.1 (by have := Hlen.2; omega)) $$ [$Hown]
      · iframe #; ipureintro; exact Hhn
      iframe Hhf2 Hw Hri
      iframe Hrc Hlt
      iexists t
      isplitr
      · ipureintro; exact hm
      simp only [hro, Bool.false_eq_true, ↓reduceIte]
      isplitl; rotate_left
      · iintro %hon
        ihave ⟨%tw2, %hm2, %L2, %Hg2, #Hhb2, #HpAf2⟩ := Hgate $$ %hon
        rw [hon]
        iexists tw2
        isplitr
        · ipureintro; exact Hg2.1
        iunfold writeGrantOn
        iexists hm2, L2
        iframe HpAf2
        isplitr
        · ipureintro; exact Hg2.2
        iapply hdrBoundM_tok $$ Hhb2
      iunfold txnAppliedAns
      iexists tw, hm', rq', t', x, x', l, skip
      isplitr
      · ipureintro
        exact ⟨Hst.1, Hst.2.1, Hst.2.2.1, Hst.2.2.2.1, Hst.2.2.2.2.1, rfl, Hst.2.2.2.2.2.1, Hlen.1, Hlen.2,
          Hst.2.2.2.2.2.2⟩
      simp only [apply.txnOutcomeIs, apply.noSpaceErrIs, Bool.false_eq_true, ↓reduceIte]
      iframe Hout Hrtc Hcert HMint Hwit Hcok Hrcpt HQv
      try (ipureintro; exact Hwf)
      try (ipureintro; trivial)
    · obtain ⟨-, Hne⟩ := Hre
      -- (kvscw, #84) the error's `Error()` is no KV refusal's description, unless it is a map key
      ihave #Pa : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth $$ []
      · iPkgInit
      ihave #Pr : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3 $$ []
      · iPkgInit
      ihave #Pe : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors $$ []
      · iPkgInit
      ihave #Pl : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.lease $$ []
      · iPkgInit
      ihave #Pm : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc $$ []
      · iPkgInit
      ihave #Pc : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
      · iPkgInit
      -- (hServe kvNR, 2026-12-12) at an auth-off member, no refusal (`txnErrOkM_nrOff`)
      imod (txnErrOkM_nrOff ρ.kv.au hau s E ρ γr tok F t (opDepQ d) err Hne)
        $$ Pr Pa Pe Pl Pm Pc Hsrv Hsrd Hfail with ⟨Hfail, #HnrL, #HmU2⟩
      imodintro
      iapply HΦ
      iunfold kvAnswer
      iright
      isplitr
      · iapply srvErrIs_of_applyErrIs _ Hne $$ HaE
      ihave ⟨Hfail, #Hhint⟩ := txnErrOkM_hint _ _ _ _ _ _ _ _ _ Hne $$ Pr Pa Pe Pl Pm Hfail
      isplitr
      · iintro !> %hL
        obtain ⟨t', ht', -, hM⟩ := hL
        iapply Hhint; ipureintro; exact hM
      ihave ⟨Hfail, #HpS⟩ := txnErrOkM_pass _ _ _ _ _ _ _ _ _ Hne $$ Pr Pa Pe Pl Pm Hfail
      isplitr
      · iapply errMsgUnlisted_mono _ _ _ (fun m h => h) $$ HmU2
      isplitl; rotate_left
      · iapply nrErrL_mono _ _ (fun hM => ⟨t, hm, hro, hM⟩) $$ HnrL
      try simp only
      iframe Hrc Hlt
      iexists t
      isplitr
      · ipureintro; exact hm
      simp only [hro, Bool.false_eq_true, ↓reduceIte]
      ihave ⟨Hfail, Hres⟩ := txnErrOkM_res $$ Hfail
      iframe Hfail Hres HpS
  · -- a read-only transaction: read locally
    ihave #Hdep' := kvDep_of_depM ρ.kv.au s E ρ γr tok d $$ Hdep
    simp only [hro, ↓reduceIte] at hT
    iapply wp_fupd
    wp_apply hT $$ [Hlt Hcred Hrc] as %resp %err ⟨Hlt, Hrc, Hcred, Hres⟩
    · iframe #; iframe Hlt Hcred Hrc
      isplitr
      · simp only [traceutil.ownTraceOpt]; itrivial
      ipureintro
      first
        | exact fun _ => ⟨hg hro, Hany⟩
        | exact ⟨fun _ => ⟨hg hro, Hany⟩, fun h => by cases h⟩
    ihave #Hcore := srvKVCoreM_of_readM ρ.kv.au s E γr $$ Hsrd
    icases Hres with (⟨%Herr, #Hcls, Hok'⟩ | ⟨%Hne, #HaE, #HwO, #HeR⟩)
    · obtain ⟨rfl, Hrn⟩ := Herr
      iunfold txnReadOkM at Hok'
      icases Hok' with ⟨%log, #Hcert, Hcok, #Hrcp, %Hlen, Hlin, HQl, #Hresp, Hown, #Hrtc⟩
      imod depQ_leases_none ρ.kv.au (txn.txnSerializable t) E γr log _ $$ Hcore HQl with HQl
      imodintro
      iapply HΦ
      iunfold kvAnswer
      ihave #Hresp' := Hresp
      iunfold txn.txnResponseIs at Hresp'
      icases Hresp' with ⟨-, #Hf⟩
      iunfold txn.txnRespFieldsIs at Hf
      icases Hf with ⟨%h, #Hhf, %Hhn, #Hrev, -⟩
      ileft
      isplitr
      · ipureintro; exact ⟨rfl, Hrn⟩
      iexists h, W64 ((log.length : Int) - 1)
      ihave ⟨#Hhf2, Hw, Hri⟩ := hdr_of_own _ h _ (mvcc.api.mvccReaders E.γ 1)
        (w64_last_ne_zero log Hlen.2.1 Hlen.2.2.1) $$ [$Hown]
      · iframe #; ipureintro; exact Hhn
      iframe Hhf2 Hw Hri
      simp only
      iframe Hrc Hlt
      iexists t
      isplitr
      · ipureintro; exact hm
      simp only [hro, ↓reduceIte]
      iframe Hcred
      isplitl [Hcok Hlin HQl]
      · iunfold txnReadAnsM
        iexists log
        iframe Hcert Hcok Hrcp Hresp Hlin HQl Hrtc
        ipureintro; exact ⟨Hlen.1, Hlen.2.1, Hlen.2.2.1, rfl, Hlen.2.2.2⟩
      iintro %hon
      iunfold txnAuthed
      icases Hcls with ⟨%info, %m, %Hm, #Hc, #Hib, #Hpb, #Hf⟩
      iexists info, m
      iframe Hc Hpb Hf
      isplitr
      · ipureintro; exact Hm
      rw [hon]
      iapply infoBoundM_tok $$ Hib
    · ihave #Pc : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
      · iPkgInit
      ihave #Pl : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.lease $$ []
      · iPkgInit
      ihave #Pm : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc $$ []
      · iPkgInit
      ihave #Pa : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth $$ []
      · iPkgInit
      ihave #Pe : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors $$ []
      · iPkgInit
      imod nrErr_txnWhyOut_offAt ρ.kv.au hau s E γr n tok t err Hne $$ Pc Pl Pm Pa Pe Hsrd Hcca HwO with #HNR
      imodintro
      iapply HΦ
      iunfold kvAnswer
      iright
      isplitr
      · iapply srvErrIs_of_applyErrIs _ Hne $$ HaE
      isplitr
      · iintro !> %hL
        exfalso
        obtain ⟨t', ht', hr', -⟩ := hL
        rw [hm] at ht'; cases ht'; rw [hro] at hr'; cases hr'
      isplitr
      · iapply errMsgUnlisted_mono _ (fun m => m ∉ go_etcd_io.etcd.cache.v3.kvRefusalDescs ∧
            m ∉ go_etcd_io.etcd.cache.v3.refusalDescs) _ (fun m h => h)
        iapply errMsgUnlisted_of_txnRoErrIsNR _ Hne $$ Pa Pe HeR
      isplitl; rotate_left
      · iapply nrErrL_of_nrErr $$ HNR
      try simp only
      iframe Hrc Hlt
      iexists t
      isplitr
      · ipureintro; exact hm
      simp only [hro, ↓reduceIte]
      iframe Hcred HeR



/-- **The server's contract at `srvKVAnsNR`** at an auth-off member with its TLS fallback off:
`raftKV_of_serverM`'s, with `Range` and `Txn` from `kvRangeOk_of_serverNR`/`kvTxnOk_of_serverNR`
(the other conjuncts' rows are `srvKVAnsM`'s). -/
theorem raftKV_of_serverNR [_root_.Perennial.context.Assumptions]
    (hPut : EtcdServer.Put.spec (GF := GF) (hG := hG))
    (hDel : EtcdServer.DeleteRange.spec (GF := GF) (hG := hG))
    (hRange : EtcdServer.Range.spec (GF := GF) (hG := hG))
    (hTxn : EtcdServer.Txn.spec (GF := GF) (hG := hG))
    (hKV : EtcdServer.KV.spec (GF := GF) (hG := hG))
    (hsh : mvcc.api.shapes.law (GF := GF) (hG := hG))
    (hP : mvcc.api.persistent.law (GF := GF) (hG := hG))
    (hR : mvcc.api.mvccState_reachable.law (GF := GF) (hG := hG))
    (hCl : EtcdServer.Cluster.spec (GF := GF) (hG := hG))
    (hID : membership.RaftCluster.ID.spec (GF := GF) (hG := hG))
    (hMID : EtcdServer.MemberID.spec (GF := GF) (hG := hG))
    (hTerm : EtcdServer.Term.spec (GF := GF) (hG := hG))
    (hLead : EtcdServer.Leader.spec (GF := GF) (hG := hG))
    (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (wl : Option KVWl) (c : w64) (F : mvcc.Log)
    (d : KVDep GF) (n : Nat) (tok : Option GoString) (hau : ρ.kv.au = false) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ ⌜E.authMode ≠ .any⌝ ∗
        isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E γr ∗ srvAuthLb s E ∗
        (srvCfgFieldAddr s go!"ClientCertAuthEnabled" ↦□ false : IProp GF) ⊢
      raftKV s (srvKVAnsNR ρ.kv.au s E ρ γr wl c F d n tok) := by
  iintro ⟨#Hpkg, %Hany, #Hsrv, #Hsrd, #Hlb, #Hcca⟩
  ihave #HM : raftKV s (srvKVAnsM ρ.kv.au s E ρ γr wl c F d n tok) $$ []
  · iapply raftKV_of_serverM hPut hDel hRange hTxn hKV hsh hP hR hCl hID hMID hTerm hLead
      s E ρ γr wl c F d n tok
    iframe #; ipureintro; exact Hany
  iunfold raftKV at HM
  iunfold raftKV
  icases HM with ⟨-, #HPut, #HDel, -, #HGet⟩
  isplitr
  · iapply kvRangeOk_of_serverNR hRange s E ρ γr wl c F d n tok hau; iframe #; ipureintro; exact Hany
  isplitr
  · have h : kvPutOk s (srvKVAnsNR ρ.kv.au s E ρ γr wl c F d n tok) =
        kvPutOk s (srvKVAnsM ρ.kv.au s E ρ γr wl c F d n tok) := rfl
    rw [h]; iexact HPut
  isplitr
  · have h : kvDeleteOk s (srvKVAnsNR ρ.kv.au s E ρ γr wl c F d n tok) =
        kvDeleteOk s (srvKVAnsM ρ.kv.au s E ρ γr wl c F d n tok) := rfl
    rw [h]; iexact HDel
  isplitr
  · iapply kvTxnOk_of_serverNR hTxn s E ρ γr wl c F d n tok hau; iframe #; ipureintro; exact Hany
  have h : kvGetOk s (srvKVAnsNR ρ.kv.au s E ρ γr wl c F d n tok) =
      kvGetOk s (srvKVAnsM ρ.kv.au s E ρ γr wl c F d n tok) := rfl
  rw [h]; iexact HGet


/-! ### What the handler returns: no refusal (kvnr item 3) -/

/-- `grpcErrOut` is monotone in its fallback's message predicate. -/
theorem grpcErrOut_mono (P P' : GoString → Prop) (hP : ∀ m, P m → P' m) (err e : GoInterface)
    (L : Prop) : grpcErrOut (GF := GF) P err e L ⊢ grpcErrOut P' err e L := by
  iintro #G
  iunfold grpcErrOut at G
  iunfold grpcErrOut
  icases G with ⟨%mp, %M, %kf, %kc, %ka, #H1, #H2, #H3, #H4, #H5, #H6, #H7, #Hbr⟩
  iexists mp, M, kf, kc, ka
  iframe #
  icases Hbr with (H | H | ⟨%Hn, %m, #Hd, %Hm⟩)
  · ileft; iexact H
  · iright; ileft; iexact H
  · iright; iright
    isplitr
    · ipureintro; exact Hn
    iexists m
    iframe Hd
    ipureintro; exact hP m Hm

/-- No check's error is a refusal's. -/
theorem checkErr_desc_notRefusal (e : CheckErr) :
    e.desc ∉ go_etcd_io.etcd.cache.v3.refusalDescs := by
  cases e <;> decide

/-- **A check's error is no refusal** (`checkOut`: an `rpctypes` variable's error). -/
theorem checkOut_notRefusal (e : CheckErr) (resp : Loc) (err : GoInterface) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.v3rpc.rpctypes ⊢
      checkOut e resp err -∗
      go_etcd_io.etcd.cache.v3.notDescIn go_etcd_io.etcd.cache.v3.refusalDescs err := by
  iintro #Pr Hc
  iunfold checkOut at Hc
  icases Hc with ⟨-, #Hv⟩
  ihave #Hd := checkErr_descIs e err $$ Pr Hv
  iunfold txn.errVarIs at Hv
  icases Hv with ⟨%e', -, %He'⟩
  iunfold go_etcd_io.etcd.cache.v3.notDescIn
  isplitr
  · ipureintro; rw [He']; intro h; cases h
  iexists e.desc
  iframe Hd
  ipureintro; exact checkErr_desc_notRefusal e

/-- **A server error `e` that gives no refusal, mapped by `togRPCError` with a fallback that
avoids the refusals, is no refusal** (`grpcErrOut_notDescIn` at `nrErr`). -/
theorem grpcErrOut_nr (P : GoString → Prop)
    (hP : ∀ m, P m → m ∉ go_etcd_io.etcd.cache.v3.refusalDescs) (e err : GoInterface) (L : Prop)
    (hne : err ≠ GoInterface.nil) :
    grpcErrOut (GF := GF) P e err L ⊢ nrErr e -∗
      go_etcd_io.etcd.cache.v3.notDescIn go_etcd_io.etcd.cache.v3.refusalDescs err := by
  iintro #G #Hn
  iunfold nrErr at Hn
  icases Hn with ⟨#Hna, %m, #Hd, %Hm⟩
  iapply (grpcErrOut_notDescIn P e err hP hne) $$ G Hna
  iintro !> -
  iexists m
  iframe Hd
  ipureintro; exact Hm

/-- **A `Range`'s answer at `srvKVAnsNR` is no refusal** (`kvOut`'s error arm: `nrErr` of the
server's error, and the fallback's message none of the refusals'). -/
theorem kvOut_range_nr (on : Bool) (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames)
    (wl : Option KVWl) (c : w64) (F : mvcc.Log) (d : KVDep GF) (n : Nat) (tok : Option GoString)
    (cid mid : w64) (o : OpFull) (hf resp : Loc) (err : GoInterface) :
    kvOut (srvKVAnsNR on s E ρ γr wl c F d n tok) cid mid (.range o) hf resp err ⊢
      kvOut (srvKVAnsNR on s E ρ γr wl c F d n tok) cid mid (.range o) hf resp err ∗
      (⌜err = GoInterface.nil⌝ ∨
        go_etcd_io.etcd.cache.v3.notDescIn go_etcd_io.etcd.cache.v3.refusalDescs err) := by
  iintro Ho
  iunfold kvOut at Ho
  icases Ho with (⟨%Hok, Hr⟩ | ⟨%Herr, %e, %Hne, HA, #Hgo⟩)
  · isplitl
    · iunfold kvOut; ileft; iframe; ipureintro; exact Hok
    ileft; ipureintro; exact Hok.1
  · have hE : (srvKVAnsNR on s E ρ γr wl c F d n tok).err (.range o) e =
        iprop((srvKVAnsM on s E ρ γr wl c F d n tok).err (.range o) e ∗ nrErr e) := rfl
    rw [hE]
    icases HA with ⟨HA, #Hnr⟩
    isplitl [HA]
    · iunfold kvOut; iright
      isplitr
      · ipureintro; exact Herr
      iexists e
      isplitr
      · ipureintro; exact Hne
      isplitl [HA]
      · rw [hE]; iframe HA Hnr
      iexact Hgo
    iright
    iapply (grpcErrOut_nr _ (fun m h => h.2) e err _ Herr.2) $$ Hgo Hnr

/-- **A `Txn`'s answer at `srvKVAnsNR` is no refusal** (`kvOut`'s error arm: the server's error
gives no refusal at its pass-through hint, `nrErrL`, and the fallback's message none of the
refusals'; `grpcErrOut_nrL`). The server's facts are not needed any more (until 2026-12-12 a writing
transaction's error came from the gap `txnWriteNR.law`, which took them). -/
theorem kvOut_txn_nr (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames)
    (γr : ReadNames) (wl : Option KVWl) (c : w64) (F : mvcc.Log) (d : KVDep GF) (n : Nat)
    (tok : Option GoString) (cid mid : w64) (cs : List CmpModel) (ts es : List ReqOp)
    (_hau : ρ.kv.au = false) (hf resp : Loc) (err : GoInterface) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ ⌜E.authMode ≠ .any⌝ ∗
        isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E γr ∗ srvAuthLb s E ∗
        (srvCfgFieldAddr s go!"ClientCertAuthEnabled" ↦□ false : IProp GF) ⊢
      kvOut (srvKVAnsNR ρ.kv.au s E ρ γr wl c F d n tok) cid mid (.txn cs ts es) hf resp err -∗
      |={⊤}=> kvOut (srvKVAnsNR ρ.kv.au s E ρ γr wl c F d n tok) cid mid (.txn cs ts es) hf resp err ∗
      (⌜err = GoInterface.nil⌝ ∨
        go_etcd_io.etcd.cache.v3.notDescIn go_etcd_io.etcd.cache.v3.refusalDescs err) := by
  iintro - Ho
  imodintro
  iunfold kvOut at Ho
  icases Ho with (⟨%Hok, Hr⟩ | ⟨%Herr, %e, %Hne, HA, #Hgo⟩)
  · isplitl
    · iunfold kvOut; ileft; iframe; ipureintro; exact Hok
    ileft; ipureintro; exact Hok.1
  · have hE : (srvKVAnsNR ρ.kv.au s E ρ γr wl c F d n tok).err (.txn cs ts es) e =
        iprop((srvKVAnsM ρ.kv.au s E ρ γr wl c F d n tok).err (.txn cs ts es) e ∗
          nrErrL ((srvKVAnsM ρ.kv.au s E ρ γr wl c F d n tok).passL (.txn cs ts es) e) e) := rfl
    rw [hE]
    icases HA with ⟨HA, #Hnr⟩
    isplitl [HA]
    · iunfold kvOut; iright
      isplitr
      · ipureintro; exact Herr
      iexists e
      isplitr
      · ipureintro; exact Hne
      isplitl [HA]
      · rw [hE]; iframe HA Hnr
      iexact Hgo
    iright
    have hL : (srvKVAnsNR ρ.kv.au s E ρ γr wl c F d n tok).passL (.txn cs ts es) e =
        (srvKVAnsM ρ.kv.au s E ρ γr wl c F d n tok).passL (.txn cs ts es) e := rfl
    rw [hL]
    iapply (grpcErrOut_nrL _ (fun m h => h.2) e err _ Herr.2) $$ Hgo Hnr

end proofs

end v3rpc
end EtcdGrove
end Perennial
