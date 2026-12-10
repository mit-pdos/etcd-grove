/-
**The KV server's errors that are no refusals** (hServe kvNR, 2026-12-10; proof-internal, no
statement of the repository changes): the facts `grpcErrOut_notDescIn` takes, per family of the
errors `Range` and a read-only `Txn` return, so that what `togRPCError` makes of them has no
description of `refusalDescs` (the client's retry interceptor's): `nrErr e`, `e` is none of the
three auth variables whose gRPC errors are refusals (`notAuthKey`, `authRefusalKeys`) and has a
description that is no refusal's.

Every family but the auth variables is one: an `errors.New` variable of another package (by its
message cell, `errStrCell`, against the auth refusal variables' cells), a context error
(`Canceled`'s cell, `DeadlineExceeded`'s type), `fmt.Errorf`'s wrap of a context error (the model's
cell of its prefix, or Go's `*wrapError`, which has `Unwrap`). An auth variable is one unless it is
one of the three; those are excluded by the request's reason (`rangeWhyOut`, `txnWhyOut`) where the
auth store is disabled (`isServerReadM_disabledGate`), in the linking proofs.

Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.ServerKVOn

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace v3rpc

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3 go_etcd_io.etcd.server.v3.etcdserver

/-- The messages of the auth variables whose gRPC errors are refusals (`authRefusalKeys`:
`ErrUserEmpty`, `ErrInvalidAuthToken`, `ErrAuthOldRevision`; `auth/store.go`). -/
def authRefusalMsgs : List GoString :=
  [go!"auth: user name is empty", go!"auth: invalid auth token", go!"auth: revision in header is old"]

/-- A string with a prefix none of a list's strings has is none of them. -/
theorem notMem_of_prefix (pre s : GoString) (l : List GoString) (h : ∀ d ∈ l, ¬ pre <+: d) :
    pre ++ s ∉ l := fun hm => h _ hm ⟨s, rfl⟩

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **`err` gives no refusal** (persistent): it is no auth refusal key (`notAuthKey`), and it has a
description that is no refusal's (what `grpcErrOut_notDescIn` asks of a passed-through error). -/
def nrErr (err : GoInterface) : IProp GF :=
  iprop(notAuthKey err ∗ ∃ m : GoString, go_etcd_io.etcd.cache.v3.descIs err m ∗
    ⌜m ∉ go_etcd_io.etcd.cache.v3.refusalDescs⌝)

instance nrErr_persistent (err : GoInterface) : Persistent (nrErr (GF := GF) err) := by
  unfold nrErr; infer_instance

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

/-- `nrErr`'s two halves, as `grpcErrOut_notDescIn` takes them. -/
theorem nrErr_parts (err : GoInterface) :
    nrErr (GF := GF) err ⊢ notAuthKey err ∗
      □ (ctxPassed err -∗ ∃ m : GoString, go_etcd_io.etcd.cache.v3.descIs err m ∗
        ⌜m ∉ go_etcd_io.etcd.cache.v3.refusalDescs⌝) := by
  iintro #H
  iunfold nrErr at H
  icases H with ⟨#Hk, #Hd⟩
  iframe Hk
  iintro !> -
  iexact Hd

/-- **The auth refusal variables hold `errors.New` errors with their messages** (`authInit`'s
cells, `errVarCells authErrMsgs`). -/
theorem authKey_cell (X : GoString) (k : GoInterface)
    (hX : X ∈ go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.authRefusalKeys) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ⊢
      (globalAddr X ↦□ k : IProp GF) -∗ ∃ (x : Loc) (mX : GoString),
        ⌜k = interface.mkOk (go.GoType.PointerType _root_.Perennial.errors.errorString.ty) #x ∧
          mX ∈ authRefusalMsgs⌝ ∗ EtcdGrove.errStrCell x mX := by
  iintro #Pa #Hk
  ihave #Ha : (go_etcd_io.etcd.server.v3.auth.authInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Pa
  icases Ha with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, #HAC⟩
  have hmem : ∃ mX, (X, mX) ∈ go_etcd_io.etcd.server.v3.auth.authErrMsgs ∧ mX ∈ authRefusalMsgs := by
    simp only [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.authRefusalKeys, List.mem_cons,
      List.not_mem_nil, or_false] at hX
    rcases hX with rfl | rfl | rfl
    · exact ⟨go!"auth: user name is empty",
        by unfold go_etcd_io.etcd.server.v3.auth.authErrMsgs; mem_tac,
        by unfold authRefusalMsgs; mem_tac⟩
    · exact ⟨go!"auth: invalid auth token",
        by unfold go_etcd_io.etcd.server.v3.auth.authErrMsgs; mem_tac,
        by unfold authRefusalMsgs; mem_tac⟩
    · exact ⟨go!"auth: revision in header is old",
        by unfold go_etcd_io.etcd.server.v3.auth.authErrMsgs; mem_tac,
        by unfold authRefusalMsgs; mem_tac⟩
  obtain ⟨mX, hm, hr⟩ := hmem
  ihave #Hc := EtcdGrove.errVarCells_mem hm $$ HAC
  iunfold EtcdGrove.errVarCell at Hc
  icases Hc with ⟨%x, #Hx, #Hs⟩
  icombine Hk Hx gives %Heq
  iexists x, mX
  iframe Hs
  ipureintro
  exact ⟨Heq, hr⟩

/-- **An `errors.New` error of another message is no auth refusal key.** -/
theorem notAuthKey_of_cell (y : Loc) (m : GoString) (hm : m ∉ authRefusalMsgs) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ⊢
      EtcdGrove.errStrCell y m -∗
      notAuthKey (interface.mkOk (go.GoType.PointerType _root_.Perennial.errors.errorString.ty) #y) := by
  iintro #Pa #Hy
  iunfold notAuthKey
  iintro !> %X %k %hX #Hk
  ihave ⟨%x, %mX, %Hp, #Hx⟩ := authKey_cell X k hX $$ Pa Hk
  obtain ⟨Hkx, HmX⟩ := Hp
  have hne : mX ≠ m := fun h => hm (h ▸ HmX)
  ihave %Hxy := EtcdGrove.errStrCell_ne x y mX m hne $$ Hx Hy
  ipureintro
  intro he
  apply Hxy
  rw [Hkx] at he
  simp only [interface.mkOk] at he
  injection he with he
  injection he with _ hv
  exact go.intoVal_inj (V := Loc) hv

/-- **An error of another type than `*errors.errorString` is no auth refusal key.** -/
theorem notAuthKey_of_ty (ei : GoInterfaceOk)
    (hty : ei.ty ≠ go.GoType.PointerType _root_.Perennial.errors.errorString.ty) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ⊢
      notAuthKey (GoInterface.ok ei) := by
  iintro #Pa
  iunfold notAuthKey
  iintro !> %X %k %hX #Hk
  ihave ⟨%x, %mX, %Hp, -⟩ := authKey_cell X k hX $$ Pa Hk
  obtain ⟨Hkx, -⟩ := Hp
  ipureintro
  intro he
  apply hty
  rw [Hkx] at he
  simp only [interface.mkOk] at he
  injection he with he
  subst he
  rfl

/-- **An `errors.New` error's description is its message** (its `Error()` reads the cell). -/
theorem descIs_of_cell (y : Loc) (m : GoString) :
    EtcdGrove.errStrCell (GF := GF) y m ⊢ go_etcd_io.etcd.cache.v3.descIs
      (interface.mkOk (go.GoType.PointerType _root_.Perennial.errors.errorString.ty) #y) m := by
  iintro #Hy
  have hl := EtcdGrove.errorString_errLeaf y
  iapply go_etcd_io.etcd.cache.v3.descIs_of_msg
    ⟨go.GoType.PointerType _root_.Perennial.errors.errorString.ty, #y⟩ m
    (go_etcd_io.etcd.cache.v3.ptrTy_ne_etcdError _)
    (by
      show methodSet (go.GoType.PointerType _root_.Perennial.errors.errorString.ty) !!
        go!"GRPCStatus" ≠ _
      rw [hl.2.2.2.1]; simp)
  iunfold go_etcd_io.etcd.cache.v3.errorMsgIs
  iintro !> %Φ HΦ
  iunfold EtcdGrove.errStrCell at Hy
  rw [method_unfold]
  wp_auto
  iexact HΦ

/-- **An `errors.New` error whose message is neither an auth refusal variable's nor a refusal's
gives no refusal.** -/
theorem nrErr_of_cell (y : Loc) (m : GoString) (hm1 : m ∉ authRefusalMsgs)
    (hm2 : m ∉ go_etcd_io.etcd.cache.v3.refusalDescs) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ⊢
      EtcdGrove.errStrCell y m -∗
      nrErr (interface.mkOk (go.GoType.PointerType _root_.Perennial.errors.errorString.ty) #y) := by
  iintro #Pa #Hy
  iunfold nrErr
  isplitl []
  · iapply notAuthKey_of_cell y m hm1 $$ Pa Hy
  · iexists m
    isplitl []
    · iapply descIs_of_cell $$ Hy
    · ipureintro; exact hm2

/-- An `errors.New` variable with its cell (`errVarCell`) holds an error that gives no refusal, when
its message is neither an auth refusal variable's nor a refusal's. -/
theorem nrErr_of_errVarCell (X m : GoString) (e : GoInterface) (hm1 : m ∉ authRefusalMsgs)
    (hm2 : m ∉ go_etcd_io.etcd.cache.v3.refusalDescs) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ⊢
      EtcdGrove.errVarCell X m -∗ (globalAddr X ↦□ e : IProp GF) -∗ nrErr e := by
  iintro #Pa #Hc #He
  iunfold EtcdGrove.errVarCell at Hc
  icases Hc with ⟨%x, #Hx, #Hs⟩
  icombine He Hx gives %Heq
  subst Heq
  iapply nrErr_of_cell x m hm1 hm2 $$ Pa Hs

/-- **An `etcdserver/errors` variable** gives no refusal, when its message is neither an auth refusal
variable's nor a refusal's (`errorsInit`'s cells). -/
theorem nrErr_errorsVar (X m : GoString) (e : GoInterface)
    (hmem : (X, m) ∈ go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs)
    (hm1 : m ∉ authRefusalMsgs) (hm2 : m ∉ go_etcd_io.etcd.cache.v3.refusalDescs) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ⊢
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors -∗
      (globalAddr X ↦□ e : IProp GF) -∗ nrErr e := by
  iintro #Pa #Pe #He
  ihave #Hei : (go_etcd_io.etcd.server.v3.etcdserver.errors.errorsInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Pe
  icases Hei with ⟨-, -, #Hcells⟩
  ihave #Hc := EtcdGrove.errVarCells_mem hmem $$ Hcells
  iapply nrErr_of_errVarCell X m e hm1 hm2 $$ Pa Hc He

/-- **mvcc's two read errors** (`ErrFutureRev`, `ErrCompacted`) give no refusal (`mvccInit`'s
cells). -/
theorem nrErr_mvccVar (e : GoInterface) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc ⊢
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth -∗
      ((globalAddr go_etcd_io.etcd.server.v3.storage.mvcc.ErrFutureRev ↦□ e : IProp GF) ∨
        (globalAddr go_etcd_io.etcd.server.v3.storage.mvcc.ErrCompacted ↦□ e : IProp GF)) -∗
      nrErr e := by
  iintro #Pm #Pa #He
  ihave #Hm : (go_etcd_io.etcd.server.v3.storage.mvcc.mvccInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Pm
  icases Hm with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, #CC, #CF, -⟩
  icases He with (#He | #He)
  · iapply nrErr_of_errVarCell _ _ e
      (by unfold authRefusalMsgs; decide) (by unfold go_etcd_io.etcd.cache.v3.refusalDescs; decide)
      $$ Pa CF He
  · iapply nrErr_of_errVarCell _ _ e
      (by unfold authRefusalMsgs; decide) (by unfold go_etcd_io.etcd.cache.v3.refusalDescs; decide)
      $$ Pa CC He

/-- **The context package's two errors** give no refusal: `Canceled` an `errors.New` error
(`"context canceled"`), `DeadlineExceeded` a `deadlineExceededError{}` (`"context deadline
exceeded"`), of another type than the auth variables'. -/
theorem nrErr_ctxVar [_root_.Perennial.context.Assumptions] (e : GoInterface) :
    isPkgInit (PROP := IProp GF) pkg_id.context ⊢
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth -∗
      ((globalAddr _root_.Perennial.context.Canceled ↦□ e : IProp GF) ∨
        (globalAddr _root_.Perennial.context.DeadlineExceeded ↦□ e : IProp GF)) -∗ nrErr e := by
  iintro #Pc #Pa #He
  ihave Hci : (_root_.Perennial.context.isInit : IProp GF) $$ []
  · iapply _root_.Perennial.context.isInit_access $$ Pc
  iNamed Hci
  icases He with (#He | #He)
  · icases HCanceledCell with ⟨%x, #Hx, #Hs⟩
    icombine He Hx gives %Heq
    subst Heq
    ihave #Hs' : (EtcdGrove.errStrCell x go!"context canceled" : IProp GF) $$ []
    · iunfold EtcdGrove.errStrCell; iexact Hs
    iapply nrErr_of_cell x _ (by unfold authRefusalMsgs; decide)
      (by unfold go_etcd_io.etcd.cache.v3.refusalDescs; decide) $$ Pa Hs'
  · icombine He HDeadlineExceededTy gives %Heq
    subst Heq
    iunfold nrErr
    isplitl []
    · iapply notAuthKey_of_ty _ (_root_.Perennial.context.deadlineExceededError_ne_ptr _) $$ Pa
    · iexists go!"context deadline exceeded"
      isplitl []
      · iapply go_etcd_io.etcd.cache.v3.descIs_deadlineZero
      · ipureintro; unfold go_etcd_io.etcd.cache.v3.refusalDescs; decide

/-- **`fmt.Errorf(pre ++ "%w", inner)`'s error** gives no refusal when no auth refusal variable's
message nor refusal's description starts with `pre`: the model's (an `errors.New` error of message
`pre ++ s`) or Go's (a `*wrapError`, whose `Unwrap` no `*errors.errorString` has; of description
`pre ++ s`, `wrapErrIs_descIs`). -/
theorem nrErr_of_errorfWrap (ii : GoInterfaceOk) (inner : GoInterface) (pre : GoString)
    (h1 : ∀ d ∈ authRefusalMsgs, ¬ pre <+: d)
    (h2 : ∀ d ∈ go_etcd_io.etcd.cache.v3.refusalDescs, ¬ pre <+: d) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ⊢
      EtcdGrove.fmt.errorfWrapIs ii inner pre -∗ nrErr (GoInterface.ok ii) := by
  iintro #Pa #Hw
  iunfold EtcdGrove.fmt.errorfWrapIs at Hw
  icases Hw with (#Hm | #Hg)
  · iunfold EtcdGrove.fmt.modelErrIs at Hm
    icases Hm with ⟨%x, %Hx, %s, #Hs, -⟩
    subst Hx
    iapply nrErr_of_cell x (pre ++ s) (notMem_of_prefix pre s _ h1) (notMem_of_prefix pre s _ h2)
      $$ Pa Hs
  · ihave ⟨%s, #D⟩ := go_etcd_io.etcd.cache.v3.wrapErrIs_descIs ii inner pre $$ Hg
    iunfold EtcdGrove.fmt.wrapErrIs at Hg
    icases Hg with ⟨%hm, -, -⟩
    have hty : ii.ty ≠ go.GoType.PointerType _root_.Perennial.errors.errorString.ty := by
      intro h
      have hl := EtcdGrove.errorString_errLeaf null
      apply hl.2.1.2.1
      show methodSet (go.GoType.PointerType _root_.Perennial.errors.errorString.ty) !! go!"Unwrap" = _
      rw [← h]
      exact hm.2.1
    iunfold nrErr
    isplitl []
    · iapply notAuthKey_of_ty ii hty $$ Pa
    · iexists pre ++ s
      iframe D
      ipureintro; exact notMem_of_prefix pre s _ h2

/-- **The read index's errors** (`readErrIs`, non-nil) give no refusal. -/
theorem nrErr_readErrIs [_root_.Perennial.context.Assumptions] (e : GoInterface)
    (hne : e ≠ GoInterface.nil) :
    isPkgInit (PROP := IProp GF) pkg_id.context ⊢
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth -∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors -∗
      readErrIs e -∗ nrErr e := by
  iintro #Pc #Pa #Pe #H
  iunfold readErrIs at H
  icases H with (%Hn | #Hc | #Hs | #Hl | #Ht)
  · exact absurd Hn hne
  · iunfold context.isCtxErr at Hc
    icases Hc with (⟨#HcV, -⟩ | ⟨#HdV, -⟩)
    · iapply nrErr_ctxVar e $$ Pc Pa [HcV]; ileft; iexact HcV
    · iapply nrErr_ctxVar e $$ Pc Pa [HdV]; iright; iexact HdV
  · iapply nrErr_errorsVar _ go!"etcdserver: server stopped" e
      (by unfold go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs; mem_tac)
      (by unfold authRefusalMsgs; decide) (by unfold go_etcd_io.etcd.cache.v3.refusalDescs; decide)
      $$ Pa Pe Hs
  · iapply nrErr_errorsVar _ go!"etcdserver: leader changed" e
      (by unfold go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs; mem_tac)
      (by unfold authRefusalMsgs; decide) (by unfold go_etcd_io.etcd.cache.v3.refusalDescs; decide)
      $$ Pa Pe Hl
  · iapply nrErr_errorsVar _ go!"etcdserver: request timed out" e
      (by unfold go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs; mem_tac)
      (by unfold authRefusalMsgs; decide) (by unfold go_etcd_io.etcd.cache.v3.refusalDescs; decide)
      $$ Pa Pe Ht

/-- **`rangeKeys`' wrap of a context error** (`mvcc.rangeKeysErr`) gives no refusal. -/
theorem nrErr_rangeKeysErr (e : GoInterface) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ⊢
      mvcc.rangeKeysErr e -∗ nrErr e := by
  iintro #Pa #Hk
  iunfold mvcc.rangeKeysErr at Hk
  icases Hk with ⟨-, ⟨%ii, %inner, %He, #Hw⟩, -⟩
  subst He
  iapply nrErr_of_errorfWrap ii inner _
    (by unfold authRefusalMsgs; decide) (by unfold go_etcd_io.etcd.cache.v3.refusalDescs; decide)
    $$ Pa Hw

/-- **A read-only transaction's wrap of a context error** (`txn.txnRangeErr`) gives no refusal. -/
theorem nrErr_txnRangeErr (e : GoInterface) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ⊢
      txn.txnRangeErr e -∗ nrErr e := by
  iintro #Pa #Hk
  iunfold txn.txnRangeErr at Hk
  icases Hk with ⟨-, ⟨%ii, %inner, %He, #Hw⟩, -⟩
  subst He
  iapply nrErr_of_errorfWrap ii inner _
    (by unfold authRefusalMsgs; decide) (by unfold go_etcd_io.etcd.cache.v3.refusalDescs; decide)
    $$ Pa Hw

/-- **A read-only transaction's compare errors** (`txn.checkRoErrIs`: mvcc's two) give no refusal. -/
theorem nrErr_checkRoErrIs (e : GoInterface) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc ⊢
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth -∗
      txn.checkRoErrIs e -∗ nrErr e := by
  iintro #Pm #Pa #H
  iunfold txn.checkRoErrIs at H
  icases H with (⟨%ef, #Hf, %He⟩ | ⟨%ec, #Hc, %He⟩)
  · subst He
    iapply nrErr_mvccVar _ $$ Pm Pa [Hf]; ileft; iexact Hf
  · subst He
    iapply nrErr_mvccVar _ $$ Pm Pa [Hc]; iright; iexact Hc

/-- **An auth variable** (`authErrVarIs`, non-nil) gives no refusal, or is one of the three auth
refusal variables (`authRefusalKeys`), which the request's reason must exclude. -/
theorem nrErr_authErrVarIs (e : GoInterface) (hne : e ≠ GoInterface.nil) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ⊢
      authErrVarIs e -∗ nrErr e ∨
        ∃ X : GoString, ⌜X ∈ go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.authRefusalKeys⌝ ∗
          (globalAddr X ↦□ e : IProp GF) := by
  iintro #Pa #H
  iunfold authErrVarIs at H
  icases H with (%Hn | ⟨%g, %ea, %Hg, #Hge, %He⟩)
  · exact absurd Hn hne
  subst He
  by_cases hk : g ∈ go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.authRefusalKeys
  · iright
    iexists g
    iframe Hge
    ipureintro; exact hk
  ileft
  obtain ⟨⟨g', m⟩, hmem, hg⟩ := List.mem_map.1 (authErrVarNames_sub Hg.1)
  simp only at hg
  subst hg
  ihave #Ha : (go_etcd_io.etcd.server.v3.auth.authInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Pa
  icases Ha with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, #HAC⟩
  ihave #Hc := EtcdGrove.errVarCells_mem hmem $$ HAC
  -- the auth variables' messages are distinct, so `m` is an auth refusal message only for its key
  have hm1 : m ∉ authRefusalMsgs := by
    intro hr
    apply hk
    simp only [go_etcd_io.etcd.server.v3.auth.authErrMsgs, List.mem_cons, Prod.mk.injEq,
      List.not_mem_nil, or_false] at hmem
    simp only [authRefusalMsgs, List.mem_cons, List.not_mem_nil, or_false] at hr
    simp only [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.authRefusalKeys, List.mem_cons,
      List.not_mem_nil, or_false]
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      (revert hr; decide)
  have hm2 : m ∉ go_etcd_io.etcd.cache.v3.refusalDescs := by
    intro hr
    have ht : m ∈ go_etcd_io.etcd.server.v3.auth.authErrTexts := by
      rw [← go_etcd_io.etcd.server.v3.auth.authErrMsgs_snd]
      exact List.mem_map_of_mem (f := Prod.snd) hmem
    have hdis : ∀ d ∈ go_etcd_io.etcd.cache.v3.refusalDescs,
        d ∉ go_etcd_io.etcd.server.v3.auth.authErrTexts := by
      unfold go_etcd_io.etcd.cache.v3.refusalDescs go_etcd_io.etcd.server.v3.auth.authErrTexts
      decide
    exact hdis m hr ht
  iapply nrErr_of_errVarCell _ m _ hm1 hm2 $$ Pa Hc Hge

end proofs

end v3rpc
end EtcdGrove
end Perennial
