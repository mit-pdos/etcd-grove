/-
**The request path in either auth mode** (the auth plan's E3b, 2026-10-26; `notes/decisions.md`,
"E3b of the auth plan"). The wait's results (`entryWit`, `resultΨ`, `reqWaitR`, `waitInv`), the
proposer's view of the server (`srvReqFieldsAt`, `isServerReq`) and the proposal's permission
(`reqPropOk`) name the mode-off KV model (`kvModel`, `kvInvOff`); E2z found that the mode-`on` server
needs each over the mode-`on` model (`kvModel`, `kvInv`, E2q). Here are their mode-indexed
counterparts, each today's at `on = false` by definition (`resultΨM_false`, ...:
the match reduces), so nothing mode-off changes:

- (`kvModelM`, `kvModel` off and `kvModelOn … srvAuthSt0` on, merged into `kvModel` in N2, 2026-11-29.)
- `resultΨM`: the result the proposer expects, `resultΨ` off, `resultΨOn` on: the result with the
  auth state `st` and the log `lb` the entry met (`entryWitOn`: the mode-`on` model of the raft
  prefix before it is `(st, lb)`) and **the auth layer's verdict the model's** (`authTie`: a KV
  request or a revocation was rejected by the auth layer exactly when `st` does not grant it at `lb`'s lease
  items, `kvGrantedL`, and (auth-lease S3b) its outcome is lease-exact at the model's table `lt`), which the apply thread
  in the mode `on` hands over (E2t/E2y's `outcomeOn`). `reqWaitRM`, `waitInvM`, `srvReqFieldsAtM`,
  `isServerReqM`: the wait's registration and the proposer's view over it and `kvInv` (E2w).
- `resPostM`: the applied result as `processInternalRaftRequestOnce.spec` reports it with auth on.
- `reqPropOkM`: the proposal's permission **at the wire request**. In the mode `on` the check reads
  the request's principal, the header `processInternalRaftRequestOnce` fills in from the context
  (`AuthInfoFromCtx`) before it proposes, so the result `Qh hm` is a function of that header: for
  every header `hm`, `reqPropOkOn` of `withHeader rq hm` (E2w's, at the request the apply thread
  decodes); off, `reqPropOk` with a result not reading the header.
- `kv_prop_au_M`: the proposal's update from `kvInv`, at the decoded request (the stamped one,
  `proto.MarshalIRR`): `kv_prop_au` off (through `reqPropOk_wire`), `kv_prop_au_on` on.

Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ServerOnDefs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ProposeOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.KVPropOff
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvProposer
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AuthBound
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__AuthInfoFromCtx
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.KVRefused
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LeaseTags

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

section pure
variable [GooseExts]

/-- The header the server stamps is all `withHeader` changes: its kind, its KV operation, its
permissions and its shape facts are the request's. -/
theorem reqPerms_withHeader (rq : apply.IRRModel) (hm : apply.HeaderModel) :
    reqPerms (apply.withHeader rq hm) = reqPerms rq := rfl

theorem reqKVOp_withHeader (rq : apply.IRRModel) (hm : apply.HeaderModel) :
    reqKVOp (apply.withHeader rq hm) = reqKVOp rq := rfl

/-- **The principal the check reads is the stamped header's** (`kvGranted`'s `principalOf`). -/
theorem principalOf_withHeader (rq : apply.IRRModel) (hm : apply.HeaderModel) :
    apply.principalOf (apply.withHeader rq hm) = ⟨hm.username, hm.authRevision⟩ := rfl

/-- **A request the capped applier refuses is answered `ErrNoSpace`** while the alarm set `al` the entry met has a
`NOSPACE` alarm (#89; `apply/capped.go`, installed by `restoreAlarms`, `uber_applier.go:74-84`). -/
def noSpaceTie (al : AlarmSet) (rq : apply.IRRModel) (out : apply.ApplyOut) : Prop :=
  alarmHas al alarmTyNoSpace = true → apply.cappedRefuses rq = true →
    ∀ o skip, out = .dispatched o skip → o = .rejected .noSpace

end pure

section defsHF
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF] [GoLocalContext]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
attribute [local instance] GooseGlobalGS.gooseInvGS

/-- The live ids the local lessor had after applying this entry. The
snapshot is taken while the serial apply worker owns both halves of the
table agreement. The waiter can keep the observation after the worker moves on. -/
def leasePublished (E : apply.AEnv GF) (T : LeaseTable) (P : List EntryModel) : IProp GF :=
  if E.lg then iprop(∃ i : Nat, lease.leaseIdsAt (mvcc.api.mvccLeases E.γ) i T.ids ∗
    □ (⌜E.lpRow ≠ none ∨ E.rawTag ≠ none⌝ -∗ leaseTags.receipt (mvcc.api.mvccLeases E.γ) i P)) else iprop(True)

instance leasePublished_persistent (E : apply.AEnv GF) (T : LeaseTable) (P : List EntryModel) :
    Persistent (leasePublished E T P) := by
  unfold leasePublished; split <;> infer_instance

instance leasePublished_timeless (E : apply.AEnv GF) (T : LeaseTable) (P : List EntryModel) :
    Timeless (leasePublished E T P) := by
  unfold leasePublished lease.leaseIdsAt lease.lessorAt lease.lessorPinR lease.lessorPinAll
  split <;> infer_instance

end defsHF

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable {lw : GName} {Ch : apply.KChan GF} {γA : ApplyNames} {γr0 : SrvRaft}

/-- **The auth layer's verdict is the model's** (`authTie st lb lt rq out`): an application of the
request `rq` of a kind the auth layer checks (`authKVKind`: a KV request or, auth-lease S3b, a
revocation) dispatched to the outcome `o` was rejected by the auth layer only when the model's
auth state `st` (the state the entry met) does not grant it, and one not granted was rejected by the auth layer or,
(#89 piece E) while a `NOSPACE` alarm is raised, as a write by the capped applier, which runs before the auth layer
(`apply/uber_applier.go:74-84`, `apply/capped.go:33-46`), at the lease items of the log `lb` the
entry met (`kvGrantedL`: the permission check and, auth-lease S3a2 §4a option (b), the lease check of
a leased put's keys); and (auth-lease S3b) the outcome is lease-exact at the model's table `lt` before
the entry (`apply.leaseExactL`: an applied put's lease was live, a transaction's executed path's
leases were), unless the request has no lease part (`plainCover`). What the apply thread in the mode
`on` knows of every such entry it applies (E2t's `outcomeOn`, at the apply layer E2y's
`outcomeOn_of_kvOutL`), handed to the proposer with the result. (Lease timing S5 stage B, ledger 2026-12-08)
Of a request with claim `0` (every client's): a claimed revocation (the lessor's expiry path) may be skipped by the
claim check ahead of the auth layer, with no verdict to tie (`authTie_claim0`: the old tie on claim-0 requests). -/
def authTie (st : auth.AuthState) (lb : mvcc.Log) (lt : LeaseTable) (rq : apply.IRRModel)
    (out : apply.ApplyOut) : Prop :=
  apply.authKVKind (apply.dispatchKind rq) = true → rq.leaseRevokeClaim = W64 0 →
    ∀ o skip, out = .dispatched o skip →
    (o = .rejected .auth → ¬ kvGrantedL st (mvcc.leaseItemsOf (mvcc.stateAfter lb)) rq) ∧
    (¬ kvGrantedL st (mvcc.leaseItemsOf (mvcc.stateAfter lb)) rq →
      o = .rejected .auth ∨ (o = .rejected .noSpace ∧ apply.cappedRefuses rq = true)) ∧
    (plainCover rq ∨ apply.leaseExactL lt.ids rq lb o)

/-- **On a claim-0 request `authTie` is the claim-free tie** (ledger 2026-12-08): the guard is vacuous. -/
theorem authTie_claim0 (st : auth.AuthState) (lb : mvcc.Log) (lt : LeaseTable) (rq : apply.IRRModel)
    (out : apply.ApplyOut) (h0 : rq.leaseRevokeClaim = W64 0) :
    authTie st lb lt rq out ↔
      (apply.authKVKind (apply.dispatchKind rq) = true → ∀ o skip, out = .dispatched o skip →
        (o = .rejected .auth → ¬ kvGrantedL st (mvcc.leaseItemsOf (mvcc.stateAfter lb)) rq) ∧
        (¬ kvGrantedL st (mvcc.leaseItemsOf (mvcc.stateAfter lb)) rq →
          o = .rejected .auth ∨ (o = .rejected .noSpace ∧ apply.cappedRefuses rq = true)) ∧
        (plainCover rq ∨ apply.leaseExactL lt.ids rq lb o)) := by
  unfold authTie
  exact ⟨fun h hk => h hk h0, fun h hk _ => h hk⟩

/-- **An `Authenticate` entry's response** (C1's A2, 2026-10-28): unless the entry is not an
`Authenticate` or was not dispatched, the result at `ar` holds the response (`Resp`, a pointer to
an `AuthenticateResponse`) and its error, and the response is what the store returned
(`apply.authnOut`: an error and no response, or a token issued to the request's user). -/
def adminAuthnAr (γa : auth.AuthNames) (ar : Loc) (rq : apply.IRRModel) (out : apply.ApplyOut) :
    IProp GF :=
  iprop(⌜apply.dispatchKind rq ≠ .authenticate ∨ ∀ o b, out ≠ .dispatched o b⌝ ∨
    ∃ (am : apply.AuthenticateModel) (v : go_etcd_io.etcd.server.v3.etcdserver.apply.Result)
      (resp : Loc),
      ⌜rq.authenticate = some am ∧
        v.Resp' = interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.api.v3.etcdserverpb.AuthenticateResponse.ty)
          #resp⌝ ∗
      ar ↦□ v ∗ apply.authnOut γa am.name resp v.Err')

/-- **An `Authenticate` result's response, in the auth mode `on`** (C1's A3, 2026-10-28): `True`
off, and at an auth mode other than `.on` (`.any` promises nothing); at `.on γa`, `adminAuthnAr`,
the response the store returned, owned, for the waiter. -/
def authnArM (on : Bool) (E : apply.AEnv GF) (ar : Loc) (rq : apply.IRRModel) (out : apply.ApplyOut) :
    IProp GF :=
  match on with
  | false => iprop(True)
  | true =>
    match E.authMode with
    | .on γa => adminAuthnAr γa ar rq out
    | _ => iprop(True)

theorem authnArM_false (E : apply.AEnv GF) (ar : Loc) (rq : apply.IRRModel) (out : apply.ApplyOut) :
    authnArM (GF := GF) false E ar rq out = iprop(True) := rfl

/-- **Not an `Authenticate`: nothing to carry.** -/
theorem authnArM_of_ne (on : Bool) (E : apply.AEnv GF) (ar : Loc) (rq : apply.IRRModel)
    (out : apply.ApplyOut) (h : apply.dispatchKind rq ≠ .authenticate) :
    ⊢ authnArM (GF := GF) on E ar rq out := by
  cases on
  · simp only [authnArM]; itrivial
  simp only [authnArM]
  cases E.authMode with
  | offN _ => itrivial
  | any => itrivial
  | on γa => iunfold adminAuthnAr; ileft; ipureintro; exact Or.inl h

/-- **At the server's auth mode `.on γa`**, `adminAuthnAr` is `authnArM`'s. -/
theorem authnArM_of_on (E : apply.AEnv GF) (γa : auth.AuthNames) (ar : Loc) (rq : apply.IRRModel)
    (out : apply.ApplyOut) (hM : E.authMode = .on γa) :
    adminAuthnAr (GF := GF) γa ar rq out ⊢ authnArM true E ar rq out := by
  simp only [authnArM, hM]
  iintro H; iexact H

/-- **Why the auth store refuses a principal the permissions `ps` at the state `st`** (persistent; error reasons,
2026-12-22): auth is on, and the error is `isOpPermitted`'s (`auth/store.go:868-906` at the pin), in its order: the
revision `0`, no user given (`ErrUserEmpty`); a revision below the store's (`ErrAuthOldRevision`); or, at a current
revision, one of `ps` not covered for the user, if it exists (`ErrPermissionDenied`). -/
def permRejAt (st : auth.AuthState) (ai : auth.AuthInfoM) (ps : List apply.Perm3) (err : GoInterface) :
    IProp GF :=
  iprop(⌜st.enabled = true⌝ ∗
    ((auth.authErrOf .userEmpty err ∗ ⌜ai.rev = 0⌝) ∨
     (auth.authErrOf .authOldRevision err ∗ ⌜ai.rev ≠ 0 ∧ ai.rev < st.revision⌝) ∨
     (auth.authErrOf .permissionDenied err ∗ ⌜ai.rev ≠ 0 ∧ st.revision ≤ ai.rev ∧
        ∃ p ∈ ps, ∀ u, st.users !! ai.user = some u →
          ¬ auth.isRoot u ∧ auth.coversX st u p.2.2 p.1 p.2.1 = false⌝)))

instance permRejAt_persistent (st : auth.AuthState) (ai : auth.AuthInfoM) (ps : List apply.Perm3)
    (err : GoInterface) : Persistent (permRejAt (GF := GF) st ai ps err) := by
  unfold permRejAt; infer_instance

/-- **Why the auth layer rejected a put without a lease** (persistent; error reasons, 2026-12-22), at the auth state
`st` the entry met: the result's error is the store's refusal of the request's principal (`permRejAt`). A put with a
lease, also refused for the lease's other keys, a delete and a transaction are not tied. -/
def putRejTie (ar : Loc) (rq : apply.IRRModel) (st : auth.AuthState) (out : apply.ApplyOut) : IProp GF :=
  iprop(□ ∀ (o : OpFull) (skip : Bool),
    ⌜apply.dispatchKind rq = .put ∧ rq.put = some o ∧ o.leaseID = W64 0 ∧
      out = .dispatched (.rejected .auth) skip⌝ →
    ∃ v : go_etcd_io.etcd.server.v3.etcdserver.apply.Result, ar ↦□ v ∗
      permRejAt st (auth.authInfoM (apply.principalOf rq)) (reqPerms rq) v.Err')

instance putRejTie_persistent (ar : Loc) (rq : apply.IRRModel) (st : auth.AuthState)
    (out : apply.ApplyOut) : Persistent (putRejTie (GF := GF) ar rq st out) := by
  unfold putRejTie; infer_instance

/-- Of a request other than a put, the tie is free. -/
theorem putRejTie_nonPut (ar : Loc) (rq : apply.IRRModel) (st : auth.AuthState) (out : apply.ApplyOut)
    (h : apply.dispatchKind rq ≠ .put) : ⊢ putRejTie (GF := GF) ar rq st out := by
  unfold putRejTie
  iintro !> %o %skip %hc
  exact absurd hc.1 h

/-- Of an outcome other than the auth layer's rejection, the tie is free. -/
theorem putRejTie_ne (ar : Loc) (rq : apply.IRRModel) (st : auth.AuthState) (out : apply.ApplyOut)
    (h : ∀ skip, out ≠ .dispatched (.rejected .auth) skip) : ⊢ putRejTie (GF := GF) ar rq st out := by
  unfold putRejTie
  iintro !> %o %skip %hc
  exact absurd hc.2.2.2 (h skip)

/-- **The result `ar` of applying `rq`, with its witness, in the mode `on`** (`resultIsW`'s, with
the auth layer's verdict the model's at the auth state `st` the entry met, `authTie`; and (E3x) an
admin request's result without error the model's step from `st` succeeding, `adminTieAr`; (2026-12-22) a rejected
put's error, why, `putRejTie`; (#102 item 5) an
auth query's reply, `st`'s answer to it, `apply.authQueryAr`; and (C1's
A3) an `Authenticate`'s response, owned, `authnArM`; the lease-grant plan's 2.6, a grant's answer,
`grantArM`; the lease-expiry plan's X6, a revocation's, `opArM`; #89, a request the capped applier refuses at the
alarm set `al` the entry met answered `ErrNoSpace`, `noSpaceTie`). -/
def resultIsWOn (E : apply.AEnv GF) (γr : ReadNames) (rq : apply.IRRModel) (F : mvcc.Log)
    (ar : Loc) (lb : mvcc.Log) (st : auth.AuthState) (lt : LeaseTable) (al : AlarmSet) (cl : w64) : IProp GF :=
  iprop(⌜ar ≠ null⌝ ∗
    ∃ (y y' : apply.ApplyKV) (out : apply.ApplyOut),
      ⌜apply.applyStepCl cl rq true y y' out ∧ apply.applyFloorOk rq true F y.log out ∧ y.log = lb ∧
        out.waived = false ∧ authTie st lb lt rq out ∧ noSpaceTie al rq out⌝ ∗
      ⌜y.chain.authOn = E.authOn⌝ ∗
      apply.applyResultIs rq true y.log ar out ∗
      srvApi.kvLogLb E.γs y'.log ∗ revMinted E y.log y'.log ∗ appliedWit γr y'.log ∗
      E.Nx y'.log ∗ adminTieAr ar rq st (adminNext rq st) out ∗ putRejTie ar rq st out ∗
      apply.authQueryAr ar rq st out ∗ authnArM true E ar rq out ∗
      ⧖ (mvcc.logCh y'.log) ∗ ⌜mvcc.LogWf' y'.log ∧ y'.log.length + 3 ≤ 2 ^ 63⌝ ∗
      grantArM E ar rq out ∗ opArM E lt.ids al ar rq out)

/-- `resultIsWOn` forgets to `resultIsW`. -/
theorem resultIsW_of_on (E : apply.AEnv GF) (γr : ReadNames) (rq : apply.IRRModel) (F : mvcc.Log)
    (ar : Loc) (lb : mvcc.Log) (st : auth.AuthState) (lt : LeaseTable) (al : AlarmSet) (cl : w64) :
    resultIsWOn (GF := GF) E γr rq F ar lb st lt al cl ⊢ resultIsW E γr rq F ar lb cl := by
  iunfold resultIsWOn
  iunfold resultIsW
  iintro ⟨%Hnn, %y, %y', %out, %Hs, %Hao, Hr, Hc, Hm, Hw, Hk, -, -, -, -, #Hrc, %Hwf, Hg, Hv⟩
  isplitr
  · ipureintro; exact Hnn
  iexists y, y', out
  iframe Hr Hc Hm Hw Hk Hrc Hg
  isplitr
  · ipureintro; exact ⟨Hs.1, Hs.2.1, Hs.2.2.1, Hs.2.2.2.1⟩
  isplitr
  · ipureintro; exact Hao
  isplitr
  · ipureintro; exact Hwf
  iexists lt.ids, al; iexact Hv

/-- **The committed entry a result is of, in the mode `on`** (`entryWit`'s, see the file header):
the mode-`on` model of the raft prefix before it is `(st, lb, lt)`, the auth state, the log and
(auth-lease S3b) the table the entry met; (the auth plan's E3t, 2026-10-27) and the auth state after it, the model's of the prefix
through it, published (`authPubAt E.authMode`: a reader holding it is checked at states no older); (#102 item 9,
2026-12-22) and this store's log has reached the model's through it (`kvLogLb`: a later read is of a log no
older). -/
def entryWitOn (E : apply.AEnv GF) (ρ : ReqNames) (rq : apply.IRRModel) (lb : mvcc.Log)
    (st : auth.AuthState) (lt : LeaseTable) (al : AlarmSet) (cl : w64) : IProp GF :=
  iprop(∃ (L : List EntryModel) (m : Nat) (e : EntryModel) (id : w64) (γf : GName),
    srvRLogLb ρ.raft L ∗ idClaimAny ρ.ids id e.data γf ∗
    ⌜L[m]? = some e ∧ e.typ = W32 0 ∧ apply.irrDecode e.data = some rq ∧
      apply.irrId rq = some id ∧
      kvFold ρ.kv (L.take m) = (st, lb, lt) ∧ kvAlarms ρ.kv.c0 (L.take m) = al ∧ reqClaim ρ (L.take m) = cl⌝ ∗
    authPubAt E.authMode (kvFold ρ.kv (L.take (m + 1))).1 ∗
    leasePublished E (kvLeases ρ.kv (L.take (m + 1))) (L.take (m + 1)) ∗
    srvApi.kvLogLb E.γs (kvModel ρ.kv (L.take (m + 1))))

instance entryWitOn_persistent (E : apply.AEnv GF) (ρ : ReqNames) (rq : apply.IRRModel)
    (lb : mvcc.Log) (st : auth.AuthState) (lt : LeaseTable) (al : AlarmSet) (cl : w64) :
    Persistent (entryWitOn (GF := GF) E ρ rq lb st lt al cl) := by
  unfold entryWitOn; infer_instance

/-- **The result the proposer expects in the mode `on`** (`resultΨ`'s, with `resultIsWOn` and
`entryWitOn` at the auth state and the log the entry met, with the state after it published). -/
def resultΨOn (E : apply.AEnv GF) (ρ : ReqNames) (rq : apply.IRRModel) (F : mvcc.Log)
    (x : GoInterface) : IProp GF :=
  iprop(∃ (ar : Loc) (lb : mvcc.Log) (st : auth.AuthState) (lt : LeaseTable) (al : AlarmSet) (cl : w64),
    ⌜x = interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.apply.Result.ty) #ar⌝ ∗
    apply.resTrace ar ∗ resultIsWOn E ρ.rd rq F ar lb st lt al cl ∗ entryWitOn E ρ rq lb st lt al cl)

/-- **The result the proposer expects, in the auth mode `on`**: `resultΨ` off, `resultΨOn` on. -/
def resultΨM (E : apply.AEnv GF) (ρ : ReqNames) (rq : apply.IRRModel) (F : mvcc.Log) :
    GoInterface → IProp GF :=
  resultΨOn E ρ rq F


theorem resultΨM_true (E : apply.AEnv GF) (ρ : ReqNames) (rq : apply.IRRModel) (F : mvcc.Log) :
    resultΨM (GF := GF) E ρ rq F = resultΨOn E ρ rq F := rfl

/-- **What the proposer learns of the model at the entry its result is of**, the outcome `out` met
at the log `lb` after the committed prefix `L`, in both modes: `(st, lb, lt)` the model of `L` and the
auth layer's verdict the model's grant at `st`, the outcome lease-exact at the model's table `lt`
(`authTie`). (2026-12-08, #90 7510790394: the mode-off arm was `kvModel γk L = lb` alone, which
dropped the tie the apply thread's result carries in both modes, `resultΨM = resultΨOn`.) (#89 step 3 P3, b4) A
request capped at `L` (`cappedAt`) was refused by the capped applier (`ErrNoSpace`), so a successful apply is not
capped. -/
def modelOutM (on : Bool) (γk : KVNames) (rq : apply.IRRModel) (L : List EntryModel)
    (lb : mvcc.Log) (out : apply.ApplyOut) : Prop :=
  match on with
  | false => ∃ st lt, kvFold γk L = (st, lb, lt) ∧
      authTie st lb lt rq out ∧ (cappedAt γk rq L → ∀ o skip, out = .dispatched o skip → o = .rejected .noSpace)
  | true => ∃ st lt, kvFold γk L = (st, lb, lt) ∧
      authTie st lb lt rq out ∧ (cappedAt γk rq L → ∀ o skip, out = .dispatched o skip → o = .rejected .noSpace)

/-- (#89 piece E) A request whose dispatched outcome is not the capped applier's refusal was not capped at `L`. -/
theorem modelOutM_not_capped (on : Bool) (γk : KVNames) (rq : apply.IRRModel) (L : List EntryModel)
    (lb : mvcc.Log) (o : apply.Outcome) (skip : Bool) (hns : o ≠ .rejected .noSpace)
    (h : modelOutM on γk rq L lb (.dispatched o skip)) : ¬ cappedAt γk rq L := by
  intro hc
  cases on <;>
  · obtain ⟨_, _, -, -, hcap⟩ := h
    exact hns (hcap hc o skip rfl)

/-- **An admin result's tie as the proposer reports it, in the auth mode `on`** (E3x): `True` off;
on, `adminTieAr` at the auth state the mode-`on` model of the committed prefix `L` reaches (the
state the entry met) and the model's step from it. -/
def adminTieM (on : Bool) (γk : KVNames) (rq : apply.IRRModel) (L : List EntryModel) (ar : Loc)
    (out : apply.ApplyOut) : IProp GF :=
  match on with
  | false => iprop(True)
  | true =>
    let st := (kvFold γk L).1
    adminTieAr ar rq st (adminNext rq st) out

instance adminTieM_persistent (on : Bool) (γk : KVNames) (rq : apply.IRRModel)
    (L : List EntryModel) (ar : Loc) (out : apply.ApplyOut) :
    Persistent (adminTieM (GF := GF) on γk rq L ar out) := by
  cases on <;> unfold adminTieM <;> infer_instance

/-- **An admin request applied without error, as the proposer learns it, in the auth mode `on`**
(E3x): nothing off; on, an admin request's step from the state the mode-`on` model of the committed
prefix `L` reaches succeeded (`adminStepOk`), to the model's step (`adminNext`): the state after
the entry, `kvRaftOfOn` of `L` and the entry. -/
def adminDoneM (on : Bool) (γk : KVNames) (rq : apply.IRRModel) (L : List EntryModel) : Prop :=
  match on with
  | false => True
  | true =>
    let st := (kvFold γk L).1
    apply.needAdminPermission rq = true → adminStepOk rq st (adminNext rq st)

/-- **The applied result as the proposer reports it, in the auth mode `on`** (the success post of
`processInternalRaftRequestOnce.spec` with auth on): `resultIsW`'s, at the committed prefix `L` before the
entry, with what the proposer learns of the model there (`modelOutM`); (C1's A3) an
`Authenticate`'s response, `authnArM`; (strict M1, 2026-11-06) the log after's receipt, well formed
and short (`resultIsW`'s); (the lease-grant plan's 2.6) a grant's answer, `grantArM`; (the
lease-expiry plan's X6) a revocation's, `opArM`. -/
def resPostM (on : Bool) (E : apply.AEnv GF) (ρ : ReqNames) (rq : apply.IRRModel) (F : mvcc.Log)
    (ar : Loc) (L : List EntryModel) : IProp GF :=
  iprop(⌜ar ≠ null⌝ ∗
    ∃ (y y' : apply.ApplyKV) (out : apply.ApplyOut),
      ⌜apply.applyStepCl (reqClaim ρ L) rq true y y' out ∧ apply.applyFloorOk rq true F y.log out ∧
        out.waived = false ∧ modelOutM on ρ.kv rq L y.log out⌝ ∗
      ⌜y.chain.authOn = E.authOn⌝ ∗
      apply.applyResultIs rq true y.log ar out ∗
      srvApi.kvLogLb E.γs y'.log ∗ revMinted E y.log y'.log ∗ appliedWit ρ.rd y'.log ∗
      E.Nx y'.log ∗ adminTieM on ρ.kv rq L ar out ∗
      putRejTie ar rq (kvAuth ρ.kv L) out ∗ apply.authQueryAr ar rq (kvAuth ρ.kv L) out ∗
      authnArM on E ar rq out ∗
      ⧖ (mvcc.logCh y'.log) ∗ ⌜mvcc.LogWf' y'.log ∧ y'.log.length + 3 ≤ 2 ^ 63⌝ ∗
      grantArM E ar rq out ∗ opArM E (kvLeases ρ.kv L).ids (kvAlarms ρ.kv.c0 L) ar rq out)

end defs

section defsHF
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF] [GoLocalContext]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
attribute [local instance] GooseGlobalGS.gooseInvGS

/-- **The auth state after a request's entry, published, in the auth mode `on`** (the auth plan's
E3t, 2026-10-27; persistent): the entry `e` of `rq'` committed right after the
prefix `L` (`L ++ [e]`), and with auth on the mode-`on` model's auth state after it published (`authPubAt`: a
reader holding it is checked at states no older, `Range.spec` with auth on). What the apply thread hands the
waiter (`entryWitOn`), as the proposer reports it. (#102 item 9, 2026-12-22) In both modes also that this store's
log has reached the model's of `L ++ [e]` (`kvLogLb`). -/
def pubAfterM (on : Bool) (E : apply.AEnv GF) (ρ : ReqNames) (rq' : apply.IRRModel)
    (L : List EntryModel) : IProp GF :=
  match on with
  | false => iprop(∃ e : EntryModel, srvRLogLb ρ.raft (L ++ [e]) ∗
      ⌜e.typ = W32 0 ∧ e.data ≠ [] ∧ apply.irrDecode e.data = some rq'⌝ ∗
      leasePublished E (kvLeases ρ.kv (L ++ [e])) (L ++ [e]) ∗ srvApi.kvLogLb E.γs (kvModel ρ.kv (L ++ [e])))
  | true => iprop(∃ e : EntryModel, srvRLogLb ρ.raft (L ++ [e]) ∗
      ⌜e.typ = W32 0 ∧ e.data ≠ [] ∧ apply.irrDecode e.data = some rq'⌝ ∗
      authPubAt E.authMode (kvRaftOfOn ρ.kv.c0 ρ.kv.ch0 (srvAuthSt0, ρ.kv.log0, []) (L ++ [e])).1 ∗
      leasePublished E (kvLeases ρ.kv (L ++ [e])) (L ++ [e]) ∗ srvApi.kvLogLb E.γs (kvModel ρ.kv (L ++ [e])))

instance pubAfterM_persistent (on : Bool) (E : apply.AEnv GF) (ρ : ReqNames) (rq' : apply.IRRModel)
    (L : List EntryModel) : Persistent (pubAfterM (GF := GF) on E ρ rq' L) := by
  cases on <;> unfold pubAfterM <;> infer_instance

end defsHF

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable {lw : GName} {Ch : apply.KChan GF} {γA : ApplyNames} {γr0 : SrvRaft}


/-- **An `Authenticate`'s answer, as `raftRequest` reports it, in the auth mode `on`** (C1's A3,
2026-10-28): `True` off (and at an auth mode other than `.on`); on, unless the request is not an
`Authenticate`, the answer is a pointer to an `AuthenticateResponse`, frozen (the reply the handler
sends as it is: the backend wrote its last field, `Header`; #81 R-W D10, ledger 2026-12-05:
`EtcdPb.authenticateRespRoC`, its header and token read-only, its hidden cells in protobuf's invariant),
no unknown fields, whose token is issued to the request's user (`auth.tokIssued`) at a positive index
(`auth.tokIdxPos`; #84 part 2 authnPos A′, 2026-12-08). -/
def authnAnsM (on : Bool) (E : apply.AEnv GF) (rq : apply.IRRModel) (resp : GoInterface) : IProp GF :=
  match on with
  | false => iprop(True)
  | true =>
    match E.authMode with
    | .on γa => iprop(⌜apply.dispatchKind rq ≠ .authenticate⌝ ∨
        ∃ (am : apply.AuthenticateModel) (rp : Loc) (c : EtcdPb.AuthenticateRespC),
          ⌜rq.authenticate = some am ∧
            resp = interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.api.v3.etcdserverpb.AuthenticateResponse.ty) #rp⌝ ∗
          EtcdPb.authenticateRespRoC rp c ∗ ⌜c.uf = []⌝ ∗ auth.tokIssued γa c.token am.name ∗
          ⌜auth.tokIdxPos c.token⌝)
    | _ => iprop(True)

theorem authnAnsM_false (E : apply.AEnv GF) (rq : apply.IRRModel) (resp : GoInterface) :
    authnAnsM (GF := GF) false E rq resp = iprop(True) := rfl

/-- **An `Authenticate`'s answer from its result** (C1's A3): a result `ar` dispatched without
error carries its response (`authnArM`), which `raftRequest` returns as its answer. -/
theorem authnAnsM_of_ar (on : Bool) (E : apply.AEnv GF) (ar : Loc) (rq : apply.IRRModel)
    (o : apply.Outcome) (skip : Bool) (v : go_etcd_io.etcd.server.v3.etcdserver.apply.Result)
    (hve : v.Err' = GoInterface.nil) :
    authnArM (GF := GF) on E ar rq (.dispatched o skip) ⊢ ar ↦□ v -∗ authnAnsM on E rq v.Resp' := by
  cases on
  · iintro - -; simp only [authnAnsM]; itrivial
  simp only [authnArM, authnAnsM]
  cases E.authMode with
  | offN _ => iintro - -; itrivial
  | any => iintro - -; itrivial
  | on γa =>
    simp only
    iintro Hau #Hv
    iunfold adminAuthnAr at Hau
    icases Hau with (%Hn | ⟨%am, %v', %resp, %Hr, #Hv', Hout⟩)
    · ileft; ipureintro
      rcases Hn with Hn | Hn
      · exact Hn
      · exact absurd rfl (Hn o skip)
    icombine Hv Hv' gives %Hvv
    subst Hvv
    iright
    iunfold apply.authnOut at Hout
    icases Hout with (⟨%He, -⟩ | ⟨-, %w, #Hw, %Hwu, #Ht, %Htip⟩)
    · exact absurd hve He.1
    iexists am, resp, w
    isplitr
    · ipureintro; exact Hr
    iframe Hw Ht
    ipureintro; exact ⟨Hwu, Htip⟩

/-- **The apply thread's answer, as `raftRequest` reports it, in the auth mode `on`** (`appliedOk`'s
at the committed prefix `L` before the entry, with `modelOutM`; and (E3x) an admin request's step
succeeded, `adminDoneM`; (C1's A3) an `Authenticate`'s response and its token's issue,
`authnAnsM`); (strict M1, 2026-11-06) the log after's receipt, well formed and short (`resPostM`'s);
(the lease-grant plan's 2.6) a grant's answer, `grantAnsM`; (the lease-expiry plan's X6) a
revocation's, `revokeAnsM`; (#102 item 5) an auth query's, `apply.authQueryAnsIs`. -/
def appliedOkM (on : Bool) (E : apply.AEnv GF) (ρ : ReqNames) (rq' : apply.IRRModel) (F : mvcc.Log)
    (resp : GoInterface) (L : List EntryModel) : IProp GF :=
  iprop(∃ (x x' : apply.ApplyKV) (o : apply.Outcome) (skip : Bool),
    ⌜apply.applyStep rq' true x x' (.dispatched o skip) ∧ apply.kvFloorOk rq' true F x.log o ∧
      skip = false ∧ modelOutM on ρ.kv rq' L x.log (.dispatched o skip) ∧ adminDoneM on ρ.kv rq' L⌝ ∗
    apply.dispatchAnswer rq' x.log skip resp GoInterface.nil null o ∗ srvApi.kvLogLb E.γs x'.log ∗
    revMinted E x.log x'.log ∗ appliedWit ρ.rd x'.log ∗ E.Nx x'.log ∗
    authnAnsM on E rq' resp ∗
    ⧖ (mvcc.logCh x'.log) ∗ ⌜mvcc.LogWf' x'.log ∧ x'.log.length + 3 ≤ 2 ^ 63⌝ ∗
    grantAnsM E rq' o resp ∗ revokeAnsM E (kvLeases ρ.kv L).ids rq' resp ∗
    alarmAnsM (kvAlarms ρ.kv.c0 L) rq' resp ∗ apply.authQueryAnsIs resp rq' (kvAuth ρ.kv L))

/-- **The apply thread's result `ar` of `rq` at the committed prefix `L`, in the auth mode `on`**
(auth-mediation M4, 2026-11-21): `resultIs`'s, with the outcome not waived, what the proposer learns
of the model at `L` (`modelOutM`) and, with auth on, an admin request's tie (`adminTieM`: a refused
outcome names why, the request's principal not admitted at the auth state `L` reaches), all of the
one outcome `out` the step took. What `resPostM` gives of a result whatever its error. -/
def resultIsM (on : Bool) (E : apply.AEnv GF) (ρ : ReqNames) (rq : apply.IRRModel) (F : mvcc.Log)
    (ar : Loc) (L : List EntryModel) : IProp GF :=
  iprop(⌜ar ≠ null⌝ ∗
    ∃ (y y' : apply.ApplyKV) (out : apply.ApplyOut),
      ⌜apply.applyStepCl (reqClaim ρ L) rq true y y' out ∧ apply.applyFloorOk rq true F y.log out ∧
        out.waived = false ∧ modelOutM on ρ.kv rq L y.log out⌝ ∗
      ⌜y.chain.authOn = E.authOn⌝ ∗
      apply.applyResultIs rq true y.log ar out ∗
      srvApi.kvLogLb E.γs y'.log ∗ revMinted E y.log y'.log ∗ adminTieM on ρ.kv rq L ar out ∗
      putRejTie ar rq (kvAuth ρ.kv L) out)

/-- **An `Authenticate` refused at apply, in the auth mode `on`** (#84 part 2 (a5)'s tie, 2026-12-06;
persistent): `True` off and at an auth mode other than `.on`; at `.on γa`, unless the request is no
`Authenticate` the apply dispatches (another kind, or one needing an admin permission, which the
auth layer may reject), its error is an auth error variable's (`auth.authErrOf`) and is
`ErrAuthNotEnabled` only with auth off at some recorded state (`auth.notEnabled`): the apply's
`authnOut`. -/
def authnErrM (on : Bool) (E : apply.AEnv GF) (rq : apply.IRRModel) (err : GoInterface) : IProp GF :=
  match on with
  | false => iprop(True)
  | true =>
    match E.authMode with
    | .on γa => iprop(⌜apply.dispatchKind rq ≠ .authenticate ∨ apply.needAdminPermission rq = true⌝ ∨
        (∃ e : auth.AuthErr, ⌜e ≠ .permissionDenied ∧ e ≠ .userEmpty⌝ ∗ auth.authErrOf e err) ∗ auth.notEnabled (.on γa) err)
    | _ => iprop(True)

instance authnErrM_persistent (on : Bool) (E : apply.AEnv GF) (rq : apply.IRRModel)
    (err : GoInterface) : Persistent (authnErrM (GF := GF) on E rq err) := by
  unfold authnErrM
  cases on
  · infer_instance
  · dsimp only
    split <;> infer_instance

/-- **The tie of a dispatched result** (#84 part 2 (a5)): an `Authenticate`'s result read with its
error carries the apply's verdict (`authnArM`'s `authnOut`). -/
theorem authnErrM_of_ar (on : Bool) (E : apply.AEnv GF) (ar : Loc) (rq : apply.IRRModel)
    (o : apply.Outcome) (skip : Bool) (v : go_etcd_io.etcd.server.v3.etcdserver.apply.Result)
    (err : GoInterface) (hv : v.Err' = err) (hne : err ≠ GoInterface.nil) :
    authnArM (GF := GF) on E ar rq (.dispatched o skip) -∗ ar ↦□ v -∗ authnErrM on E rq err := by
  subst hv
  cases on
  · iintro - -
    unfold authnErrM
    ipureintro; trivial
  · unfold authnArM authnErrM
    dsimp only
    rcases hm : E.authMode with γo | _ | γa
    all_goals (try simp only)
    all_goals try (iintro - -; ipureintro; trivial)
    iintro Hau #Hv
    unfold adminAuthnAr
    icases Hau with (%Hk | ⟨%am, %v', %resp, %Hr, #Hv', Hout⟩)
    · rcases Hk with Hk | Hk
      · ileft; ipureintro; exact Or.inl Hk
      · exact absurd rfl (Hk o skip)
    · icombine Hv Hv' gives %Hvv
      subst Hvv
      iright
      unfold apply.authnOut
      icases Hout with (⟨-, #HaO, #HnE⟩ | ⟨%He, -⟩)
      · iframe HaO HnE
      · exact absurd He hne

/-- **The tie read out** (#84 part 2 (a2)): with auth on at `γa`, of an `Authenticate` needing no
admin permission, the apply's error is an auth error variable's, and `ErrAuthNotEnabled` only with
auth off. -/
theorem authnErrM_on (E : apply.AEnv GF) (γa : auth.AuthNames) (hγa : E.authMode = .on γa)
    (rq : apply.IRRModel) (err : GoInterface) (hk : apply.dispatchKind rq = .authenticate)
    (hn : apply.needAdminPermission rq = false) :
    authnErrM (GF := GF) true E rq err ⊢
      (∃ e : auth.AuthErr, ⌜e ≠ .permissionDenied ∧ e ≠ .userEmpty⌝ ∗ auth.authErrOf e err) ∗ auth.notEnabled (.on γa) err := by
  unfold authnErrM
  simp only [hγa]
  iintro (%h | H)
  · rcases h with h | h
    · exact absurd hk h
    · rw [hn] at h; cases h
  · iexact H

/-- A request the auth layer may reject (one needing an admin permission) owes no tie. -/
theorem authnErrM_of_admin (on : Bool) (E : apply.AEnv GF) (rq : apply.IRRModel) (err : GoInterface)
    (h : apply.needAdminPermission rq = true) : ⊢ authnErrM (GF := GF) on E rq err := by
  unfold authnErrM
  cases on
  · ipureintro; trivial
  · dsimp only
    split
    · ileft; ipureintro; exact Or.inr h
    · ipureintro; trivial

/-- **A request applied with the error `err`, in the auth mode `on`** (auth-mediation M4):
`appliedErr`'s, at a committed prefix `L` before the entry, with the result as `resultIsM` gives it
(with auth on, an admin request refused at apply: why, at the auth state `L` reaches); (kvscw
P3, #84, 2026-12-05) the proposal's result `Q` at `L` (`□ Q L`: the update fired whatever the apply's
error, as on success; a refused put's or txn's caller reads its refusal at the state of `L`); and (#84
part 2 (a5), 2026-12-06) an `Authenticate` refused at apply: the apply's verdict (`authnErrM`). -/
def appliedErrM (on : Bool) (E : apply.AEnv GF) (ρ : ReqNames) (rq' : apply.IRRModel) (F : mvcc.Log)
    (err : GoInterface) (Q : List EntryModel → IProp GF) : IProp GF :=
  iprop(∃ (ar : Loc) (v : go_etcd_io.etcd.server.v3.etcdserver.apply.Result) (L : List EntryModel),
    ar ↦□ v ∗ ⌜v.Err' = err⌝ ∗ srvRLogLb ρ.raft L ∗ resultIsM on E ρ rq' F ar L ∗ □ Q L ∗
    authnErrM on E rq' err)

/-- The apply's verdict out of `appliedErrM` (#84 part 2 (a5)). -/
theorem authnErrM_of_appliedErrM (on : Bool) (E : apply.AEnv GF) (ρ : ReqNames) (rq' : apply.IRRModel)
    (F : mvcc.Log) (err : GoInterface) {Q : List EntryModel → IProp GF} :
    appliedErrM (GF := GF) on E ρ rq' F err Q ⊢ authnErrM on E rq' err := by
  iunfold appliedErrM
  iintro ⟨%ar, %v, %L, -, -, -, -, -, #Ht⟩
  iexact Ht

/-- `appliedErrM` forgets to `appliedErr` at every mode. -/
theorem appliedErr_of_M (on : Bool) (E : apply.AEnv GF) (ρ : ReqNames) (rq' : apply.IRRModel)
    (F : mvcc.Log) (err : GoInterface)
    -- (ledger 2026-12-07) a request with claim `0` (every client's): no claim skips it, its step `applyStep`
    (h0 : rq'.leaseRevokeClaim = W64 0) {Q : List EntryModel → IProp GF} :
    appliedErrM (GF := GF) on E ρ rq' F err Q ⊢ appliedErr E rq' F err := by
  iunfold appliedErrM
  iunfold appliedErr
  iintro ⟨%ar, %v, %L, #Hv, %He, -, Hr, -⟩
  iexists ar, v
  iframe Hv
  isplitr
  · ipureintro; exact He
  iunfold resultIsM at Hr
  iunfold resultIs
  icases Hr with ⟨%Hnn, %y, %y', %out, %Hs, %Hao, Hres, Hc, Hm, -⟩
  isplitr
  · ipureintro; exact Hnn
  iexists y, y', out
  iframe Hres Hc Hm
  isplitr
  · ipureintro; exact ⟨apply.applyStep_of_Cl (apply.not_claimSkips_claim0 h0) Hs.1, Hs.2.1⟩
  ipureintro; exact Hao

/-- **`appliedErrM` from the pieces of `resPostM`** (the error branch of `raftRequest`): the result
`ar` read with the error `err`, the committed prefix `L`, and the step's outcome `out` with its
result, receipts and admin tie. -/
theorem appliedErrM_intro (on : Bool) (E : apply.AEnv GF) (ρ : ReqNames) (rq' : apply.IRRModel)
    (F : mvcc.Log) (err : GoInterface) (Q : List EntryModel → IProp GF) (ar : Loc)
    (v : go_etcd_io.etcd.server.v3.etcdserver.apply.Result) (L : List EntryModel)
    (y y' : apply.ApplyKV) (out : apply.ApplyOut) (hv : v.Err' = err) (hnn : ar ≠ null)
    (hs : apply.applyStepCl (reqClaim ρ L) rq' true y y' out ∧ apply.applyFloorOk rq' true F y.log out ∧
      out.waived = false ∧ modelOutM on ρ.kv rq' L y.log out) (hao : y.chain.authOn = E.authOn) :
    srvRLogLb ρ.raft L -∗ ar ↦□ v -∗ apply.applyResultIs rq' true y.log ar out -∗
      srvApi.kvLogLb E.γs y'.log -∗ revMinted E y.log y'.log -∗ adminTieM on ρ.kv rq' L ar out -∗
      putRejTie ar rq' (kvAuth ρ.kv L) out -∗ □ Q L -∗ authnErrM on E rq' err -∗
      appliedErrM (GF := GF) on E ρ rq' F err Q := by
  iintro #HL #Hv Hres Hc Hm Ht #HrP #HQ #HaT
  iunfold appliedErrM
  iexists ar, v, L
  iframe Hv HL HQ HaT
  isplitr
  · ipureintro; exact hv
  iunfold resultIsM
  isplitr
  · ipureintro; exact hnn
  iexists y, y', out
  iframe Hres Hc Hm Ht HrP
  isplitr
  · ipureintro; exact hs
  ipureintro; exact hao

/-- **The server's registration condition, in the auth mode `on`** (`reqWaitR` with `resultΨM`). -/
def reqWaitRM (ρ : ReqNames) (E : apply.AEnv GF) (id : w64)
    (Ψ : GoInterface → IProp GF) : IProp GF :=
  iprop(∃ (d : List w8) (rq : apply.IRRModel) (γf : GName) (F : mvcc.Log), idClaim ρ.ids id d γf ∗
    floorAt γf F ∗ ⌜apply.irrDecode d = some rq ∧ Ψ = resultΨM E ρ rq F ∧ idPfx id = ρ.ids.pfx⌝)

/-- **The server's wait, in the auth mode `on`** (`waitInv` with `reqWaitRM`). -/
def waitInvM (w : GoInterface) (ρ : ReqNames) (E : apply.AEnv GF) : IProp GF :=
  iprop((∃ RD : IProp GF, isWait w ρ.ids ρ.wait (reqWaitRM ρ E) RD) ∗
    idWaitIs ρ.ids ρ.ids.key ρ.wait)

instance waitInvM_persistent (w : GoInterface) (ρ : ReqNames) (E : apply.AEnv GF) :
    Persistent (waitInvM (GF := GF) w ρ E) := by
  unfold waitInvM; infer_instance

/-- **The applied and committed indices' invariants in the auth mode `on`** (`srvIndexInvs` at
`false`, by definition; the auth plan's E3r, 2026-10-27: with auth on the server's applied index's
invariant is `srvAppliedInvM`, the only one at its atomic). -/
def srvIndexInvsM (s : Loc) (E : apply.AEnv GF) : IProp GF :=
  iprop(∃ γr : ReadNames, srvAppliedInvM s E γr ∗ srvCommittedInv s γr)

instance srvIndexInvsM_persistent (s : Loc) (E : apply.AEnv GF) :
    Persistent (srvIndexInvsM (GF := GF) s E) := by
  unfold srvIndexInvsM; infer_instance

/-- **The server as a proposer sees it** (`srvReqFieldsAt` with `waitInvM`, the merged `kvInv`, and (E3r)
`srvIndexInvsM`; M2's apply side, item 19: the certificates' invariant `kvCertInv`; the compaction mode's tie
`kvTieM` went with the field, Stage B′). (No-mode N3 m5a, 2026-12-06) Every built server runs the auth store
(`.on γa`), so the fields are one form; the Bool `au`, the deployment's auth setting, is recorded by
`isServerReqM` (`⌜ρ.kv.au = au⌝`) and unused here. -/
def srvReqFieldsAtM (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (v : ReqFields) :
    IProp GF :=
  iprop(structFieldRef EtcdServer go!"reqIDGen" s ↦□ v.gen ∗ idGen ρ.ids v.gen (srvFloorFact E) ∗
    structFieldRef EtcdServer go!"w" s ↦□ v.w ∗ waitInvM v.w ρ E ∗
    srvRaftNode s ρ.raft ∗
    srvCfgFieldAddr s go!"MaxRequestBytes" ↦□ v.maxReq ∗
    srvCfgFieldAddr s go!"ServerFeatureGate" ↦□ v.fg ∗ isFeatureGate v.fg ∗
    srvCfgFieldAddr s go!"ClientCertAuthEnabled" ↦□ v.cca ∗
    srvCfgFieldAddr s go!"ElectionTicks" ↦□ v.electionTicks ∗
    srvCfgFieldAddr s go!"TickMs" ↦□ v.tickMs ∗
    structFieldRef EtcdServer go!"authStore" s ↦□ v.auth ∗ isReqAuth v.auth E.RD ∗
    structFieldRef EtcdServer go!"done" s ↦□ v.done ∗ srvDoneChan v.done ∗
    structFieldRef EtcdServer go!"memberID" s ↦□ v.memberID ∗
    srvAtomicU64 (structFieldRef EtcdServer go!"lead" s) ∗
    structFieldRef EtcdServer go!"cluster" s ↦□ v.cluster ∗
    structFieldRef raftNodeConfig go!"transport"
      (structFieldRef raftNode go!"raftNodeConfig" (structFieldRef EtcdServer go!"r" s)) ↦□ v.tr ∗
    srvPeersOk ρ.raft.raft v.cluster v.cid v.tr ∗
    srvIndexInvsM s E ∗
    srvMintInv ρ ∗ kvInv ρ.raft ρ.kv ∗
    kvCertInv ρ.raft ρ.kv ∗ ⌜structFieldRef EtcdServer go!"Cfg" s ≠ null ∧
      v3rpc.etcdMaxRequestBytesOk (uint.nat v.maxReq)⌝)

instance srvReqFieldsAtM_persistent (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames)
    (v : ReqFields) : Persistent (srvReqFieldsAtM (GF := GF) s E ρ v) := by
  unfold srvReqFieldsAtM; infer_instance

/-- **The header a request is stamped with names its context's principal, in the auth mode `on`**
(persistent; the auth plan's E3zb): `True` off; on, the header's user is the empty one and its auth
revision `0` (the header of an `Authenticate`, or of a context without a user: `processInternalRaftRequestOnce`
sets neither field; the apply thread then grants it no key; the revision since the error reasons, 2026-12-22, so
that a refusal at another revision names the caller's own principal), or the user, at the header's auth revision, is bound to the token `tok` the request carries
(`principalBound`: it was issued to that user, or the server's TLS fallback is on; by the token since
perheap C1a, 2026-11-18, until then by the context through the pure `auth.ctxTokenOf`). -/
def hdrBoundM (on : Bool) (s : Loc) (E : apply.AEnv GF) (tok : Option GoString)
    (hm : apply.HeaderModel) : IProp GF :=
  match on with
  | false => iprop(True)
  | true => iprop(⌜hm.username = (zeroValDef : GoString) ∧ hm.authRevision = W64 0⌝ ∨
      principalBound (srvTLSId s) E.authMode tok
        (some (go_etcd_io.etcd.server.v3.auth.AuthInfo.mk hm.username hm.authRevision)))

instance hdrBoundM_persistent (on : Bool) (s : Loc) (E : apply.AEnv GF) (tok : Option GoString)
    (hm : apply.HeaderModel) : Persistent (hdrBoundM (GF := GF) on s E tok hm) := by
  cases on <;> unfold hdrBoundM <;> infer_instance

/-- **The auth info a read's check saw is the caller's** (persistent; E3zb: `hdrBoundM`'s, for an
auth info): with auth on, the empty user (`doSerialize`'s stand-in for a context with none), or one
bound to the request's token `tok` (`principalBound`). Off, `True`. -/
def infoBoundM (on : Bool) (s : Loc) (E : apply.AEnv GF) (tok : Option GoString)
    (info : go_etcd_io.etcd.server.v3.auth.AuthInfo) : IProp GF :=
  match on with
  | false => iprop(True)
  | true => iprop(⌜info.Username' = (zeroValDef : GoString)⌝ ∨
      principalBound (srvTLSId s) E.authMode tok (some info))

instance infoBoundM_persistent (on : Bool) (s : Loc) (E : apply.AEnv GF) (tok : Option GoString)
    (info : go_etcd_io.etcd.server.v3.auth.AuthInfo) :
    Persistent (infoBoundM (GF := GF) on s E tok info) := by
  cases on <;> unfold infoBoundM <;> infer_instance

-- (`putRefusedAt`, `txnRefusedAt`: in `KVRefused.lean`.)

/-- **What a transaction's apply error says of its update** (kvscw P3, #84, 2026-12-05): of a
plain transaction (keep-lease puts admitted, `txn.txnPlainK`: kvscw P5) or (#90, 2026-12-08) a leased one
(`txnPlainL`: its `putIgnVal k (some l)` is refused at a missing key too), if the error is
`etcdserver/errors.ErrKeyNotFound`'s, the client's update fired at a state where the transaction is
refused (`txnRefusedAt`), with its result `Q` there. -/
def txnRefusedRes (t : TxnModel) (Q : KVState → IProp GF) (err : GoInterface) : IProp GF :=
  iprop(⌜txn.txnPlainK t ∨ txnPlainL t⌝ →
    txn.errVarIs go_etcd_io.etcd.server.v3.etcdserver.errors.ErrKeyNotFound err -∗
      ∃ σ : KVState, Q σ ∗ ⌜txnRefusedAt t σ⌝)

/-- `txnRefusedRes` of an error other than `ErrKeyNotFound`'s holds vacuously. -/
theorem txnRefusedRes_ne (t : TxnModel) (Q : KVState → IProp GF) (err kn : GoInterface)
    (hne : err ≠ kn) :
    (globalAddr go_etcd_io.etcd.server.v3.etcdserver.errors.ErrKeyNotFound ↦□ kn : IProp GF) ⊢
      txnRefusedRes t Q err := by
  iintro #Hkn
  iunfold txnRefusedRes
  iintro %_ #He
  iunfold txn.errVarIs at He
  icases He with ⟨%e, #He, %Hee⟩
  icombine Hkn He gives %h
  exact absurd (Hee.trans h.symm) hne

/-- **A KV write's apply error at the deployment's auth setting `au`** (persistent; I-N, the serving
path's answers; hServe G3′, 2026-12-12, ledger of that date): at `au = false` the apply thread's error
for a put, a delete or a writing transaction is one of `kvApplyErrIs` (no auth store's): the auth
layer's verdict is the model's (`authTie`, in `raftRequest`'s `appliedErrM`) at the fold's auth state
of the committed prefix, which `kvInv` keeps disabled (`appliedErrM_kvApplyErrAt`). -/
def kvApplyErrAt (au : Bool) (err : GoInterface) : IProp GF :=
  iprop(□ (⌜au = false⌝ → kvApplyErrIs err))

instance kvApplyErrAt_persistent (au : Bool) (err : GoInterface) :
    Persistent (kvApplyErrAt (GF := GF) au err) := by
  unfold kvApplyErrAt; infer_instance

/-- At the setting `true`, `kvApplyErrAt` holds of every error. -/
theorem kvApplyErrAt_true (err : GoInterface) : ⊢ kvApplyErrAt (GF := GF) true err := by
  unfold kvApplyErrAt
  iintro !> %h
  cases h

/-- **A writing transaction's error, in the auth mode `on`**: the wire transaction `tw` either
applied with an error (`appliedErr`, at the header the server stamped, bound to the context with
auth on: `hdrBoundM on`) or was deposited (`srvMaybeDeposited`; kvscw P2: with which error,
`propErrIs`); applied, what `ErrKeyNotFound`'s error says of the update (`txnRefusedRes`, kvscw P3),
and (hServe G3′, 2026-12-12) at the setting `on = false` that the error is no auth store's
(`kvApplyErrAt`). It replaces `txnErrOkOn`. It
implies `txnErrOk` at every mode (`txnErrOkM_elim`). -/
def txnErrOkM (on : Bool) (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (tok : Option GoString)
    (F : mvcc.Log) (t : TxnModel) (Q : KVState → IProp GF) (err : GoInterface) : IProp GF :=
  iprop(∃ tw : txn.TxnModelW, ⌜tw.toModel = t⌝ ∗
    ((∃ (hm : apply.HeaderModel) (rq' : apply.IRRModel),
      ⌜rq' = apply.withHeader (irrTxn tw) hm⌝ ∗ appliedErr E rq' F err ∗
        hdrBoundM on s E tok hm ∗ txnRefusedRes t Q err ∗ kvApplyErrAt on err) ∨
    (propErrIs err ∗ propFailIs E.authMode err ∗ srvMaybeDeposited ρ (irrTxn tw))))

theorem txnErrOkM_elim (on : Bool) (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (tok : Option GoString)
    (F : mvcc.Log) (t : TxnModel) (Q : KVState → IProp GF) (err : GoInterface) :
    txnErrOkM (GF := GF) on s E ρ tok F t Q err ⊢ txnErrOk E ρ F t err := by
  unfold txnErrOkM txnErrOk
  iintro ⟨%tw, %Ht, (⟨%hm, %rq', %Hw, Ha, -⟩ | ⟨-, Hd⟩)⟩
  · iexists tw; isplitr
    · ipureintro; exact Ht
    ileft; iexists hm, rq'; iframe Ha; ipureintro; exact Hw
  · iexists tw; isplitr
    · ipureintro; exact Ht
    iright; iexact Hd

/-- `txnErrOkM_elim` with which error (kvscw P3, #84): applied, what `ErrKeyNotFound`'s says of the
update (`txnRefusedRes`); deposited, the proposal's (`propErrIs`). -/
theorem txnErrOkM_res (on : Bool) (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (tok : Option GoString)
    (F : mvcc.Log) (t : TxnModel) (Q : KVState → IProp GF) (err : GoInterface) :
    txnErrOkM (GF := GF) on s E ρ tok F t Q err ⊢
      txnErrOk E ρ F t err ∗ (txnRefusedRes t Q err ∨ propErrIs err) := by
  unfold txnErrOkM txnErrOk
  iintro ⟨%tw, %Ht, (⟨%hm, %rq', %Hw, Ha, -, HrR, -⟩ | ⟨#HpE, Hd⟩)⟩
  · isplitl [Ha]
    · iexists tw; isplitr
      · ipureintro; exact Ht
      ileft; iexists hm, rq'; iframe Ha; ipureintro; exact Hw
    ileft; iexact HrR
  · isplitl [Hd]
    · iexists tw; isplitr
      · ipureintro; exact Ht
      iright; iexact Hd
    iright; iexact HpE

/-- A header with the empty user at the revision `0` is bound (`hdrBoundM`). -/
theorem hdrBoundM_empty (on : Bool) (s : Loc) (E : apply.AEnv GF) (tok : Option GoString)
    (hm : apply.HeaderModel) (h : hm.username = (zeroValDef : GoString)) (hr : hm.authRevision = W64 0) :
    ⊢ hdrBoundM (GF := GF) on s E tok hm := by
  cases on <;> unfold hdrBoundM
  · itrivial
  · ileft; ipureintro; exact ⟨h, hr⟩

/-- A header stamped from an auth info the store bound to the context (`ctxBoundOrTLS`, with auth
on) is bound (`hdrBoundM`). -/
theorem hdrBoundM_of_ctxBound (on : Bool) (s : Loc) (E : apply.AEnv GF) (tok : Option GoString)
    (a : Loc) (id : w64) (user : GoString) (rev : w64) :
    (⌜on = true⌝ → ctxBoundOrTLS s E.authMode tok a) ∗ authInfoIs a user rev ⊢
      hdrBoundM (GF := GF) on s E tok ⟨id, user, rev⟩ := by
  cases on <;> unfold hdrBoundM
  · iintro -; itrivial
  · iintro ⟨Hb, #Hai⟩
    ihave #Hb' := Hb $$ %rfl
    iright
    iapply principalBound_of_ctxBoundOrTLS s E.authMode tok a user rev $$ [$Hb' $Hai]

/-- An auth info with the empty user is bound. -/
theorem infoBoundM_empty (on : Bool) (s : Loc) (E : apply.AEnv GF) (tok : Option GoString)
    (info : go_etcd_io.etcd.server.v3.auth.AuthInfo)
    (h : info.Username' = (zeroValDef : GoString)) :
    ⊢ infoBoundM (GF := GF) on s E tok info := by
  cases on <;> unfold infoBoundM
  · itrivial
  · ileft; ipureintro; exact h

/-- An auth info the store bound to the token (`ctxBoundOrTLS`, with auth on) is bound. -/
theorem infoBoundM_of_ctxBound (on : Bool) (s : Loc) (E : apply.AEnv GF) (tok : Option GoString)
    (a : Loc) (user : GoString) (rev : w64) :
    (⌜on = true⌝ → ctxBoundOrTLS s E.authMode tok a) ∗ authInfoIs a user rev ⊢
      infoBoundM (GF := GF) on s E tok ⟨user, rev⟩ := by
  cases on <;> unfold infoBoundM
  · iintro -; itrivial
  · iintro ⟨Hb, #Hai⟩
    ihave #Hb' := Hb $$ %rfl
    iright
    iapply principalBound_of_ctxBoundOrTLS s E.authMode tok a user rev $$ [$Hb' $Hai]

/-- **The server, as a proposer sees it, at the deployment's auth setting `au`** (persistent): its fields
(`srvReqFieldsAtM`), its store's bound request side (`srvAuthBound`, E3zb: the header a request is stamped
with names its context's principal), the auth store running (`E.authMode.isOn`: every built server is
`.on γa`), and (no-mode N3 m5a, 2026-12-06) the cluster's auth setting `au` (`ρ.kv.au`, `KVNames.au`): at
`false` no `AuthEnable` commits (`kvInv`), so the store stays disabled and the off arms of the specs keyed on
it hold. (#90 pg77 (c), approved #84 7613089422) And the apply environment at the KV names' minimum TTL
(`E.mt = ρ.kv.lt.mt`, `srvLpFix`'s): the answered TTL of a grant (`apply.grantRespIs`) is the lease clock's. -/
def isServerReqM (au : Bool) (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) : IProp GF :=
  iprop((∃ v : ReqFields, srvReqFieldsAtM s E ρ v) ∗
    (srvAuthBound s E ∗ ⌜E.authMode.isOn = true⌝) ∗ ⌜ρ.kv.au = au ∧ E.mt = ρ.kv.lt.mt⌝)

instance isServerReqM_persistent (au : Bool) (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) :
    Persistent (isServerReqM (GF := GF) au s E ρ) := by
  unfold isServerReqM; infer_instance

/-- The server's built part's store has the bound request side (`srvUberBase`'s, E3zb), once the
token provider is ready (`auth.tpReady`, auth-schema-fix S1 option A). -/
theorem srvAuthBound_of_uberBase (s : Loc) (ua : GoInterface) (E : apply.AEnv GF)
    (h : E.authMode.isOn = true) :
    srvUberBase (GF := GF) s ua E Ch ⊢ □ (auth.tpReady E.authMode -∗ srvAuthBound s E) := by
  iintro #Hb !> #Hrdy
  iunfold srvUberBase at Hb
  icases Hb with ⟨%au, %le, #Hauf, -, -, -, %stl, -, -, -, #HbB⟩
  iunfold srvAuthBound
  iexists au
  iframe Hauf
  iapply HbB $$ [] Hrdy
  ipureintro; exact h

theorem isServerReqM_split (au : Bool) (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) :
    isServerReqM (GF := GF) au s E ρ ⊣⊢
      (∃ v : ReqFields, srvReqFieldsAtM s E ρ v) ∗
        (srvAuthBound s E ∗ ⌜E.authMode.isOn = true⌝) ∗ ⌜ρ.kv.au = au ∧ E.mt = ρ.kv.lt.mt⌝ := by
  unfold isServerReqM; exact .rfl

/-- The proposer's view records the deployment's auth setting. -/
theorem isServerReqM_au (au : Bool) (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) :
    isServerReqM (GF := GF) au s E ρ ⊢ ⌜ρ.kv.au = au⌝ := by
  unfold isServerReqM
  iintro ⟨-, -, %h⟩; ipureintro; exact h.1

/-- (#90 pg77 (c)) The proposer's view's apply environment is at the KV names' minimum TTL. -/
theorem isServerReqM_mt (au : Bool) (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) :
    isServerReqM (GF := GF) au s E ρ ⊢ ⌜E.mt = ρ.kv.lt.mt⌝ := by
  unfold isServerReqM
  iintro ⟨-, -, %h⟩; ipureintro; exact h.2

/-- The proposer's view has the auth store running (every built server is `.on γa`). -/
theorem isServerReqM_authOn (au : Bool) (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) :
    isServerReqM (GF := GF) au s E ρ ⊢ ⌜E.authOn = true⌝ := by
  unfold isServerReqM
  iintro ⟨-, ⟨-, %h⟩, -⟩; ipureintro; exact h

/-- **What a proposal of `rq` needs, in the auth mode `on`, with its result at the stamped header**
(see the file header): off, `reqPropOk` with a result `Qr` the header does not change (`Qh` constant);
on, for every header `hm` the server may stamp, `reqPropOkOn` of `withHeader rq hm` with the result
`Qh hm` (one resource: the client's update is spent once, at the header actually stamped).
In either mode (2026-11-02, the cluster-rows stage) an attribute request names a voter of raft's
configuration (`attrIdOk`), which the KV invariant keeps of the committed log (`kvWorkOff`'s
`attrLogOk`). -/
def reqPropOkM (on : Bool) (γ : ServerRaftNames) (γk : KVNames) (Gb : apply.HeaderModel → IProp GF)
    (rq : apply.IRRModel) (Qh : apply.HeaderModel → List EntryModel → IProp GF) : IProp GF :=
  match on with
  | false => iprop(primaryStamp γ.raft.cl rq ∗
      (∃ Qr : List EntryModel → IProp GF, reqPropOk γk rq Qr ∗ ⌜Qh = fun _ => Qr⌝) ∗
      ⌜attrIdOk γ.raft.cfg rq⌝)
  | true => iprop(primaryStamp γ.raft.cl rq ∗
      (∀ hm : apply.HeaderModel, reqPropOkOn γ γk Gb rq hm (Qh hm)) ∗
      ⌜attrIdOk γ.raft.cfg rq⌝)

/-- **A proposal's permission with its binding's conversion** (#92 7730059901): `reqPropOkM` at a binding `G`
the caller's `Gb` converts to (`grantConv`), applied at the proposal (`kv_prop_au_M`, at `⊤`, before the
commit), so that an auth-on bridge may bind the header as its view says. `G := Gb` (`reqPropOkMC_intro`) is
`reqPropOkM`'s own. Off, the binding is not read. The expiry worker can instead give its
nonzero claim, expiry evidence and update directly. Its caller ignores the result, including
refusal of a stale credential. The state transition still checks the stamped header. -/
def reqPropOkMC (on : Bool) (γ : ServerRaftNames) (γk : KVNames) (Gb : apply.HeaderModel → IProp GF)
    (rq : apply.IRRModel) (Qh : apply.HeaderModel → List EntryModel → IProp GF) : IProp GF :=
  iprop((∃ G : apply.HeaderModel → IProp GF, grantConv Gb G ∗ reqPropOkM on γ γk G rq Qh) ∨
    (⌜(revokePropOk γk.lm rq ∧ rq.leaseRevokeClaim ≠ W64 0 ∧ rqShape γk.lm rq) ∧
        Qh = fun _ _ => iprop(True)⌝ ∗ revokeEvOwn γk rq ∗ expiryUpdateOn γk rq))

/-- A permission is one with the identity conversion. -/
theorem reqPropOkMC_intro (on : Bool) (γ : ServerRaftNames) (γk : KVNames) (Gb : apply.HeaderModel → IProp GF)
    (rq : apply.IRRModel) (Qh : apply.HeaderModel → List EntryModel → IProp GF) :
    reqPropOkM (GF := GF) on γ γk Gb rq Qh ⊢ reqPropOkMC on γ γk Gb rq Qh := by
  unfold reqPropOkMC
  iintro H
  ileft; iexists Gb
  iframe H
  iapply grantConv_refl

/-- A permission at `G` with a conversion from `Gb` to `G`. -/
theorem reqPropOkMC_of_conv (on : Bool) (γ : ServerRaftNames) (γk : KVNames) (Gb G : apply.HeaderModel → IProp GF)
    (rq : apply.IRRModel) (Qh : apply.HeaderModel → List EntryModel → IProp GF) :
    grantConv (GF := GF) Gb G ∗ reqPropOkM on γ γk G rq Qh ⊢ reqPropOkMC on γ γk Gb rq Qh := by
  unfold reqPropOkMC
  iintro ⟨#Hc, H⟩
  ileft; iexists G
  iframe Hc H

/-- Conversions compose. -/
theorem reqPropOkMC_conv (on : Bool) (γ : ServerRaftNames) (γk : KVNames) (Gb G : apply.HeaderModel → IProp GF)
    (rq : apply.IRRModel) (Qh : apply.HeaderModel → List EntryModel → IProp GF) :
    grantConv (GF := GF) Gb G ∗ reqPropOkMC on γ γk G rq Qh ⊢ reqPropOkMC on γ γk Gb rq Qh := by
  unfold reqPropOkMC
  iintro ⟨#Hc, Hperm⟩
  icases Hperm with (⟨%G', #Hc', H⟩ | Hexp)
  rotate_left
  · iright; iexact Hexp
  ileft; iexists G'
  iframe H
  iapply grantConv_trans Gb G G'
  iframe Hc Hc'

/-- `reqPropOk` gives the mode-off `reqPropOkM` at a constant result. -/
theorem reqPropOkM_of_false (γ : ServerRaftNames) (γk : KVNames) (Gb : apply.HeaderModel → IProp GF)
    (rq : apply.IRRModel) (Qr : List EntryModel → IProp GF) (ha : attrIdOk γ.raft.cfg rq)
    (hn : apply.dispatchKind rq ≠ .leasePrimary) :
    reqPropOk (GF := GF) γk rq Qr ⊢ reqPropOkM false γ γk Gb rq (fun _ => Qr) := by
  iintro H
  iunfold reqPropOkM
  isplitr
  · iapply primaryStamp_other γ.raft.cl rq hn
  isplitl
  · iexists Qr
    iframe H
    ipureintro; rfl
  ipureintro; exact ha

/-- **A mode-`on` KV write's permission at any header** (`reqPropOkM true`'s write case): a plain
write of `op` (of a good shape), its
client's update fired at most once, told its grant at the client's lower bound `L₀` of the requested
log (`writeGrantG`), the result at the stamped header's grant (`grantedRes`), (#90 pg67) with a grant's commit
output (`grantOutCap`: `grantOutK` unless capped, at the proposer's time bound `τ0` and token `γg`). -/
theorem reqPropOkM_true_write (γ : ServerRaftNames) (γk : KVNames)
    (Gb : apply.HeaderModel → IProp GF) (rq : apply.IRRModel) (op : KVOp)
    (Q : KVState → IProp GF) (γc γg : GName) (τ0 : Rat) (L₀ : List EntryModel) (hp : plainReq rq)
    (hop : reqKVOp rq = some op) (hs : rqShape .none rq) (hc0 : rq.leaseRevokeClaim = W64 0) :
    (⌜rqRevGrantId γk.lm rq ≠ none⌝ → realTimeLbK γk τ0) ∗
        srvReqLogLb (GF := GF) γ L₀ ∗ kvAu1G γk (kvOpStep op) (writeGrantG γk Gb rq L₀) Q ⊢
      reqPropOkM true γ γk Gb rq
        (fun hm L => iprop(grantedRes γ.raft.log γk (apply.withHeader rq hm) γc Q L₀ L ∗
          grantOutCap γk (apply.withHeader rq hm) τ0 γg L)) := by
  iintro ⟨#Hrt, #HL₀, Hau⟩
  iunfold reqPropOkM
  isplitr
  · iapply primaryStamp_other γ.raft.cl rq (fun h => by unfold reqKVOp at hop; rw [h] at hop; simp at hop)
  isplitl
  rotate_left
  · ipureintro
    exact attrIdOk_of_kind _ _ (fun h => by unfold reqKVOp at hop; rw [h] at hop; simp at hop)
  iintro %hm
  iunfold reqPropOkOn
  iright
  ileft
  iexists op, Q, γc, γg, τ0, L₀
  iframe HL₀ Hau
  rw [rqRevGrantId_withHeader]
  iframe Hrt
  isplitr
  · ipureintro
    exact ⟨Or.inl (plainReqL_of_plainReq _ _ ⟨hp.1, putgetKind_header _ _ hp.2⟩), hop,
      rqShape_mono _ _ hs, rfl, hc0⟩
  rw [grantIdOwn_withHeader]
  iapply grantIdOwn_plain γk rq hp

/-- **A mode-`on` write proposal's permission at any header, the lease forms included**
(auth-lease S3b; `reqPropOkM_true_write` at `writePropOk`: a leased put or transaction, a grant
with its id's claim right, a revocation). -/
theorem reqPropOkM_true_writeL (γ : ServerRaftNames) (γk : KVNames)
    (Gb : apply.HeaderModel → IProp GF) (rq : apply.IRRModel) (op : KVOp)
    (Q : KVState → IProp GF) (γc γg : GName) (τ0 : Rat) (L₀ : List EntryModel) (hp : writePropOk γk.lm rq)
    (hop : reqKVOp rq = some op) (hs : rqShape γk.lm rq) (hc0 : rq.leaseRevokeClaim = W64 0) :
    (⌜rqRevGrantId γk.lm rq ≠ none⌝ → realTimeLbK γk τ0) ∗
        srvReqLogLb (GF := GF) γ L₀ ∗ kvAu1G γk (kvOpStep op) (writeGrantG γk Gb rq L₀) Q ∗
        grantIdOwn γk rq ⊢
      reqPropOkM true γ γk Gb rq
        (fun hm L => iprop(grantedRes γ.raft.log γk (apply.withHeader rq hm) γc Q L₀ L ∗
          grantOutCap γk (apply.withHeader rq hm) τ0 γg L)) := by
  iintro ⟨#Hrt, #HL₀, Hau, Hgo⟩
  iunfold reqPropOkM
  isplitr
  · iapply primaryStamp_other γ.raft.cl rq (fun h => by unfold reqKVOp at hop; rw [h] at hop; simp at hop)
  isplitl
  rotate_left
  · ipureintro
    exact attrIdOk_of_kind _ _ (fun h => by unfold reqKVOp at hop; rw [h] at hop; simp at hop)
  iintro %hm
  iunfold reqPropOkOn
  iright
  ileft
  iexists op, Q, γc, γg, τ0, L₀
  iframe HL₀ Hau
  rw [grantIdOwn_withHeader, rqRevGrantId_withHeader]
  iframe Hgo Hrt
  ipureintro
  exact ⟨hp, hop, hs, rfl, hc0⟩

/-- **A mode-`on` write-free proposal's permission at any header** (`reqPropOkM true`'s first
case). -/
theorem reqPropOkM_true_nowrite (γ : ServerRaftNames) (γk : KVNames)
    (Gb : apply.HeaderModel → IProp GF) (rq : apply.IRRModel) (hp : plainReq rq)
    (hnw : ¬ writeKind (apply.dispatchKind rq)) (hs : rqShape .none rq)
    (hat : attrIdOk γ.raft.cfg rq) :
    ⊢ reqPropOkM (GF := GF) true γ γk Gb rq (fun _ _ => iprop(True)) := by
  iunfold reqPropOkM
  isplitr
  · iapply primaryStamp_other γ.raft.cl rq (fun h => by have hk := hp.2; rw [h] at hk; simp [putgetKind] at hk)
  isplitl
  rotate_left
  · ipureintro; exact hat
  iintro %hm
  iunfold reqPropOkOn
  ileft
  isplitr
  · ipureintro
    exact ⟨Or.inl ⟨hp.1, putgetKind_header _ _ hp.2⟩, hnw, hs, rfl⟩
  · unfold disarmPropOk
    ileft; ipureintro
    intro hd
    exact putgetKind_notAlarm (putgetKind_header _ _ hp.2) hd.1

end defs

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable {lw : GName} {Ch : apply.KChan GF} {γA : ApplyNames} {γr0 : SrvRaft}

/-- **A proposal's update at the deployment's auth setting `on`, at the request the wire decodes**
(`kv_prop_au_off` at `false`, `kv_prop_au_on` at `true`, both over the one `kvInv`; see the file header):
for data `d` decoding to `rq'`, the encoding of `rq` stamped with the header `hm`, claimed under `rq'`'s
id; the result `Qh hm`. With auth on, the header bound as the caller's binding `Gb` says (the write's
grant, step 5). (No-mode N3 m5a) `hau`: the KV names' auth setting is `on` (`isServerReqM`'s). -/
theorem kv_prop_au_M (on : Bool) (γ : ServerRaftNames) (γk : KVNames) (d : List w8)
    (Gb : apply.HeaderModel → IProp GF) (rq rq' : apply.IRRModel) (hm : apply.HeaderModel)
    (Qh : apply.HeaderModel → List EntryModel → IProp GF) (hd : d ≠ [])
    (hdec : apply.irrDecode d = some rq') (hw : rq' = apply.withHeader rq hm)
    (hk : reqDataOk d rq') (id : w64) (γf : GName) (hid : apply.irrId rq' = some id)
    (hau : γk.au = on) :
    ⊢ kvInv (GF := GF) γ γk -∗ kvCertInv γ γk -∗ srvRaftLogInv γ -∗
      idClaim γk.ids id d γf -∗ idRegd γk.ids id -∗
      □ (⌜on = true⌝ → Gb hm) -∗
      reqPropOkMC on γ γk Gb rq Qh ={⊤}=∗ srvPropAu1 γ d (Qh hm) ∗ srvQInv γ (Qh hm) := by
  have hE : ↑kvN ⊆ (⊤ : CoPset) := CoPset.subseteq_top
  iintro #Hinv - - #Hcl #Hreg #Hgb Hok
  iunfold reqPropOkMC at Hok
  icases Hok with (Hok | ⟨%hexp, Hev, Hupdate⟩)
  rotate_left
  · obtain ⟨hf, rfl⟩ := hexp
    subst hw
    have hform : revokePropOk γk.lm (apply.withHeader rq hm) ∧
        (apply.withHeader rq hm).leaseRevokeClaim ≠ W64 0 ∧ rqShape γk.lm (apply.withHeader rq hm) := hf
    imod kv_prop_au_expiry γ γk d _ hd hdec hk id γf hid ⊤ hE hform
      $$ Hinv Hcl Hreg [Hev] [Hupdate] with Hau
    · rw [revokeEvOwn_withHeader]; iexact Hev
    · iExactEq Hupdate; rfl
    imodintro; iframe Hau
    iunfold srvQInv
    iintro !> %A %B - -
    imodintro; inext; iintro !>; itrivial
  cases on
  · icases Hok with ⟨%G, -, Hok⟩
    iunfold reqPropOkM at Hok
    icases Hok with ⟨#Hlead, ⟨%Qr, Hok, %HQh⟩, %Ha⟩
    subst HQh
    ihave Hok' := reqPropOk_wire γk rq rq' hm Qr hw $$ Hok
    ihave ⟨Hok', Hq⟩ := reqPropOk_qinvOn γ γk rq' Qr $$ Hok'
    ihave #Hlead : primaryStamp γ.raft.cl rq' $$ []
    · rw [hw]; iExactEq Hlead; rfl
    imod kv_prop_au_off γ γk d rq' Qr hd hdec hk id γf hid (attrIdOk_wire _ rq rq' hm hw Ha)
      ⊤ hE hau $$ Hinv Hcl Hreg Hlead Hok'
      with Hau
    imodintro
    iframe Hau
    iapply Hq $$ Hinv
  · ihave #Hgb' : □ Gb hm $$ []
    · iintro !>; iapply Hgb; ipureintro; rfl
    icases Hok with ⟨%G, #Hcv, Hok⟩
    iunfold reqPropOkM at Hok
    icases Hok with ⟨#Hlead, Hok, %Ha⟩
    -- (#92 7730059901) the caller's conversion of the stamped header's binding, at `⊤`
    imod grantConv_apply Gb G hm $$ [$Hcv $Hgb'] with #HG
    have Ha' := attrIdOk_wire _ rq rq' hm hw Ha
    ispecialize Hok $$ %hm
    subst hw
    ihave ⟨Hok, Hq⟩ := reqPropOkOn_qinv γ γ γk G rq hm (Qh hm) $$ Hok
    ihave #Hlead : primaryStamp γ.raft.cl (apply.withHeader rq hm) $$ []
    · iExactEq Hlead; rfl
    imod kv_prop_au_on γ γk d G rq hm (Qh hm) hd hdec hk id γf hid Ha' ⊤ hE hau
      $$ Hinv Hcl Hreg HG Hlead Hok with Hau
    imodintro
    iframe Hau
    iapply Hq $$ Hinv

/-- **An admin result without error, as the proposer reads it** (E3x): the tie (`adminTieM`) of a
dispatched result whose `Err` is `nil` gives the step's success (`adminDoneM`). -/
theorem adminDoneM_of_tie (on : Bool) (γk : KVNames) (rq : apply.IRRModel) (L : List EntryModel)
    (ar : Loc) (o : apply.Outcome) (skip : Bool)
    (v : go_etcd_io.etcd.server.v3.etcdserver.apply.Result) (hv : v.Err' = GoInterface.nil) :
    adminTieM (GF := GF) on γk rq L ar (.dispatched o skip) -∗ ar ↦□ v -∗
      ⌜adminDoneM on γk rq L⌝ := by
  cases on
  · iintro - -; ipureintro; trivial
  · simp only [adminTieM, adminDoneM]
    iunfold adminTieAr
    iintro (%h | %h | ⟨-, %v', #Hv', %h⟩) #Hv
    · ipureintro
      intro hn
      rcases h with h | h
      · rw [hn] at h; cases h
      · cases h
    · ipureintro
      cases h.1
    · icombine Hv Hv' gives %Heq
      subst Heq
      ipureintro
      exact fun _ => h.1 hv

variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions] in
/-- **`AuthInfoFromCtx` in the auth mode `on`, read with a lower bound `n`** (E3zb; G4, `doSerialize`):
its spec, and with auth on, over the store's bound request side (`srvAuthBound`, the store running), the auth info bound
to the token `tok` the context carries (`ctxBoundOrTLS`), why it gave no principal or an error, and
that a principal comes with the flag read `true` at a state no older than `n` or from the TLS
fallback. The context's metadata is needed only with auth on (perheap C1a, 2026-11-18). (hServe G2,
2026-12-12) In either mode, an error is `ErrInvalidAuthToken` (2026-12-22) and comes with the flag read `true` (`auth/store.go`: the store errs
only with auth enabled), the spec taken at the environment's mode with the context's token, whatever it
is (`libCtxOk`'s). -/
theorem EtcdServer.AuthInfoFromCtx.wpMLb (on : Bool)
    (hAuth : EtcdServer.AuthInfoFromCtx.spec (GF := GF) (hG := hG))
    (s : Loc) (E : apply.AEnv GF) (st : GoInterface) (cca : Bool) (ctx : GoInterfaceOk)
    (cd : context.ContextDesc (IProp GF)) (n : Nat) (tok : Option GoString) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      structFieldRef EtcdServer go!"authStore" s ↦□ st ∗ isReqAuth st E.RD ∗
      (srvAuthBound s E ∗ ⌜E.authMode.isOn = true⌝) ∗ □ auth.authPubLbM E.authMode n ∗
      srvCfgFieldAddr s go!"ClientCertAuthEnabled" ↦□ cca ∗ mvcc.txnCtx ctx cd ∗
      context.libCtxOk ctx ∗ □ (⌜on = true⌝ → auth.ctxToken (GoInterface.ok ctx) tok) ∗
      E.RD }}
    (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"AuthInfoFromCtx"))
      (Val #(GoInterface.ok ctx)))
  {{ (a : Loc) (err : GoInterface), RET (PairV #a #err); E.RD ∗ authInfoOpt a ∗ authApplyErrIs err ∗
      □ (⌜on = true⌝ → ctxBoundOrTLS s E.authMode tok a) ∗
      □ (⌜on = true⌝ → ∀ _ : a = null ∧ err = GoInterface.nil,
        auth.noPrincipalFrom E.authMode n tok) ∗
      □ (⌜on = true⌝ → ∀ _ : err ≠ GoInterface.nil,
        auth.authErrOf .invalidAuthToken err ∗ auth.enabledVerdictFrom E.authMode n true ∗
          auth.tokRefusedFrom E.authMode n tok) ∗
      □ (⌜on = true⌝ → ∀ _ : a ≠ null, auth.enabledVerdictFrom E.authMode n true ∨ srvTLSId s) ∗
      □ (∀ _ : err ≠ GoInterface.nil, auth.authErrOf .invalidAuthToken err ∗
        auth.enabledVerdictFrom E.authMode n true) }} := by
  cases on
  · -- (hServe G2, 2026-12-12) at the mode `off` too, the spec at the environment's mode `E.authMode`, the
    -- context's token whatever it is (`libCtxOk`'s): an error comes with the flag read `true`
    iintro %Φ ⟨#Hpkg, #Hst, #Hauth, #Hbd, #Hlb, #Hcca, #Hctx, #Hlib, -, Hrd⟩ HΦ
    icases Hbd with ⟨#Hbd, %hon⟩
    ihave #Hbd2 : □ (⌜E.authOn = true⌝ → srvAuthBound s E) $$ []
    · iintro !> -; iexact Hbd
    ihave #Hreqb := srvAuthBound_gate s E st $$ [$Hst $Hbd2]
    ihave ⟨%tok', #Htk⟩ := auth.ctxToken_of_libCtxOk ctx $$ Hlib
    ihave #HdaAI := auth.ctxDoneAny_of_txnCtx _ _ $$ Hctx
    iapply (hAuth s st E.RD E.authMode cca ctx n tok') $$ [Hrd] [HΦ]
    · iframe Hrd; iframe #
      first | (iintro !> %i -; itrivial) | (iintro !> %i -; imodintro; iexact Htk)
    · iintro !> %a %err ⟨Hrd, Ha, #Herr, -, -, -, #Hne, -⟩
      have hon' : E.authMode.isOn = true := hon
      iapply HΦ; iframe Hrd Ha Herr
      isplitl
      · iintro !> %h; cases h
      isplitl
      · iintro !> %h; cases h
      isplitl
      · iintro !> %h; cases h
      isplitl
      · iintro !> %h; cases h
      iintro !> %hne
      ihave ⟨#Hi, #Hv, -⟩ := Hne $$ %hon' %hne
      iframe Hi Hv
  · iintro %Φ ⟨#Hpkg, #Hst, #Hauth, #Hbd, #Hlb, #Hcca, #Hctx, #Hlib, #Htok, Hrd⟩ HΦ
    icases Hbd with ⟨#Hbd, %hon⟩
    ihave #Hbd2 : □ (⌜E.authOn = true⌝ → srvAuthBound s E) $$ []
    · iintro !> -; iexact Hbd
    ihave #Hreqb := srvAuthBound_gate s E st $$ [$Hst $Hbd2]
    ihave #HdaAI := auth.ctxDoneAny_of_txnCtx _ _ $$ Hctx
    iapply (hAuth s st E.RD E.authMode cca ctx n tok) $$ [Hrd] [HΦ]
    · iframe Hrd; iframe #
      iintro !> %i -; imodintro; iapply Htok; ipureintro; rfl
    · iintro !> %a %err ⟨Hrd, Ha, #Herr, #Hb, -, #Hz, #Hne, #Hnn⟩
      have hon' : E.authMode.isOn = true := hon
      iapply HΦ; iframe Hrd Ha Herr
      isplitl
      · iintro !> -; iapply Hb; ipureintro; exact hon'
      isplitl
      · iintro !> -; iapply Hz; ipureintro; exact hon'
      isplitl
      · iintro !> -; iapply Hne; ipureintro; exact hon'
      isplitl
      · iintro !> -; iapply Hnn; ipureintro; exact hon'
      iintro !> %hne
      ihave ⟨#Hi, #Hv, -⟩ := Hne $$ %hon' %hne
      iframe Hi Hv

variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions] in
/-- **`AuthInfoFromCtx` in the auth mode `on`** (E3zb): `wpMLb` at the lower bound `0`
(`authPubLbM_zero`), the reasons dropped. -/
theorem EtcdServer.AuthInfoFromCtx.wpM (on : Bool)
    (hAuth : EtcdServer.AuthInfoFromCtx.spec (GF := GF) (hG := hG))
    (s : Loc) (E : apply.AEnv GF) (st : GoInterface) (cca : Bool) (ctx : GoInterfaceOk)
    (cd : context.ContextDesc (IProp GF)) (tok : Option GoString) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      structFieldRef EtcdServer go!"authStore" s ↦□ st ∗ isReqAuth st E.RD ∗
      (srvAuthBound s E ∗ ⌜E.authMode.isOn = true⌝) ∗
      srvCfgFieldAddr s go!"ClientCertAuthEnabled" ↦□ cca ∗ mvcc.txnCtx ctx cd ∗
      context.libCtxOk ctx ∗ □ (⌜on = true⌝ → auth.ctxToken (GoInterface.ok ctx) tok) ∗
      E.RD }}
    (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"AuthInfoFromCtx"))
      (Val #(GoInterface.ok ctx)))
  {{ (a : Loc) (err : GoInterface), RET (PairV #a #err); E.RD ∗ authInfoOpt a ∗ authApplyErrIs err ∗
      □ (⌜on = true⌝ → ctxBoundOrTLS s E.authMode tok a) ∗
      □ (∀ _ : err ≠ GoInterface.nil, auth.authErrOf .invalidAuthToken err ∗
        auth.enabledVerdictFrom E.authMode 0 true) }} := by
  iintro %Φ ⟨#Hpkg, #Hst, #Hauth, #Hbd, #Hcca, #Hctx, #Hlib, #Htok, Hrd⟩ HΦ
  imod (authPubLbM_zero (GF := GF) E.authMode) with #Hn
  iapply (EtcdServer.AuthInfoFromCtx.wpMLb on hAuth s E st cca ctx cd 0 tok) $$ [Hrd] [HΦ]
  · iframe Hrd; iframe #
  · iintro !> %a %err ⟨Hrd, Ha, #Herr, #Hb, -, -, -, #Hv⟩
    iapply HΦ; iframe Hrd Ha Herr; iframe #

end lemmas

/-! ## A put in the mode `on` -/

local macro "mem_tac" : tactic =>
  `(tactic| repeat (first | exact List.Mem.head _ | apply List.Mem.tail))

section put
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable {lw : GName} {Ch : apply.KChan GF} {γA : ApplyNames} {γr0 : SrvRaft}

/-- **What a put of `op` needs in the mode `on`** (`putPermit`'s; auth-lease S3b: the lease `0`, or any
lease at the revocable lease mode; N1b-1: no longer a non-empty key, which only the shape of the
put's check, `kvShapeAll`, needed). The
client's update is told its grant when it fires (`writeGrantG`, at the caller's binding `Gb` and its
lower bound `L₀` of the requested log; the auth-mode merge's step 5), the lease part included. -/
def putPermitOn (γ : ServerRaftNames) (γk : KVNames) (Gb : apply.HeaderModel → IProp GF)
    (op : OpFull) (Q : KVState → IProp GF) : IProp GF :=
  iprop(⌜op.leaseID = W64 0 ∨ γk.lm = .revocable⌝ ∗ ∃ L₀ : List EntryModel, srvReqLogLb γ L₀ ∗
    kvAu1G γk (kvOpStep (.put op)) (writeGrantG γk Gb (irrPut op) L₀) Q)

/-- **A put's result in the mode `on`** at the header `hm` the server stamps and the committed log
`L` before its entry: `grantedRes` of the stamped request. -/
def putQhOn (γl : GName) (γk : KVNames) (op : OpFull) (γc : GName) (Q : KVState → IProp GF) (L₀ : List EntryModel)
    (hm : apply.HeaderModel) (L : List EntryModel) : IProp GF :=
  iprop(grantedRes γl γk (apply.withHeader (irrPut op) hm) γc Q L₀ L ∗
    grantOutCap γk (apply.withHeader (irrPut op) hm) 0 γc L)

theorem irrPut_kind (op : OpFull) : apply.dispatchKind (irrPut op) = .put := by
  simp [apply.dispatchKind, irrPut, apply.irrEmpty]

/-- A put's shape at any lease mode (its `rqOk` is `putOk`, lease-free). -/
theorem rqShape_put (lm : lease.Mode) (rq : apply.IRRModel) (hk : apply.dispatchKind rq = .put) :
    rqShape lm rq := by
  refine ⟨fun on => ⟨by rw [hk]; decide, by rw [hk]; intro h; cases h⟩, fun log hs => ?_⟩
  unfold rqSmall at hs
  unfold apply.rqOk
  rw [hk] at hs ⊢
  exact hs

/-- A grant's shape where the mode admits it. -/
theorem rqShape_grant (lm : lease.Mode) (rq : apply.IRRModel) (hg : grantPropOk lm rq) :
    rqShape lm rq := by
  refine ⟨fun on => ⟨by rw [hg.2.1]; decide, by rw [hg.2.1]; intro h; cases h⟩, fun log _ => ?_⟩
  exact (apply.rqOk_leaseGrant _ _ _ hg.2.1).2 hg

/-- A revocation's shape where the mode admits it. -/
theorem rqShape_revoke (lm : lease.Mode) (rq : apply.IRRModel) (hr : revokePropOk lm rq) :
    rqShape lm rq := by
  obtain ⟨hlm, hk⟩ := hr
  subst hlm
  refine ⟨fun on => ⟨by rw [hk.1]; decide, by rw [hk.1]; intro h; cases h⟩, fun log hs => ?_⟩
  unfold rqSmall at hs
  unfold apply.rqOk
  rw [hk.1] at hs ⊢
  exact ⟨hk, hs⟩

/-- **A put's permission in the mode `on` is its proposal's** (`putPermit_reqPropOk`'s), at a lower bound `L₀` of
the requested log that extends the caller's `L₁` (error reasons, 2026-12-22): the permit's own bound and `L₁` are
prefixes of one append-only log, so one extends the other, and a grant past the longer is one past the shorter. -/
theorem putPermitOn_reqPropOk (γ : ServerRaftNames) (γk : KVNames)
    (Gb : apply.HeaderModel → IProp GF) (op : OpFull) (Q : KVState → IProp GF) (γc : GName)
    (L₁ : List EntryModel) :
    srvReqLogLb γ L₁ ∗ putPermitOn (GF := GF) γ γk Gb op Q ⊢
      iprop(∃ L₀ : List EntryModel, ⌜L₁ <+: L₀⌝ ∗
        reqPropOkM true γ γk Gb (irrPut op) (putQhOn γ.raft.log γk op γc Q L₀)) := by
  unfold putPermitOn
  iintro ⟨#HL₁, %Hlk, %Lp, #HLp, Hau⟩
  ihave ⟨%L₀, #HL₀, %Hle, Hau⟩ : iprop(∃ L₀ : List EntryModel, srvReqLogLb γ L₀ ∗ ⌜L₁ <+: L₀⌝ ∗
      kvAu1G γk (kvOpStep (.put op)) (writeGrantG γk Gb (irrPut op) L₀) Q) $$ [Hau]
  · ihave %Hcmp : ⌜L₁ <+: Lp ∨ Lp <+: L₁⌝ $$ []
    · unfold srvReqLogLb
      iapply mono_list_lb_valid $$ HL₁ HLp
    rcases Hcmp with h | h
    · iexists Lp; iframe HLp Hau; ipureintro; exact h
    · iexists L₁; iframe HL₁
      isplitr
      · ipureintro; exact List.prefix_refl _
      iapply (kvAu1G_mono γk _ _ (writeGrantG γk Gb (irrPut op) L₁) Q
        (fun σ => writeGrantG_lb γk Gb _ Lp L₁ σ h)) $$ Hau
  have Hl := Hlk
  have hk := irrPut_kind op
  have hns : apply.noSideEffect (irrPut op) = false := by simp [apply.noSideEffect, irrPut, apply.irrEmpty]
  have hna : apply.needAdminPermission (irrPut op) = false := by
    simp [apply.needAdminPermission, irrPut, apply.irrEmpty]
  -- a plain put (lease `0`), or (auth-lease S3b) a leased one at the revocable mode
  have hp : writePropOk γk.lm (irrPut op) := by
    rcases Hl with Hl | Hl
    · have hpl : plainCover (irrPut op) := by
        unfold plainCover
        rw [hk]
        refine ⟨hns, hna, ?_⟩
        intro op' hop'
        simp only [irrPut, Option.some.injEq] at hop'
        subst hop'
        exact Hl
      exact Or.inl (plainReqL_of_plainReq _ _ ⟨hpl, putgetKind_kv _ (by simp only [hk]; simp)⟩)
    · exact Or.inl (Or.inr ⟨Hl, hns, hna, Or.inl hk⟩)
  have hop : reqKVOp (irrPut op) = some (.put op) := by unfold reqKVOp; rw [hk]; rfl
  have hs : rqShape γk.lm (irrPut op) := rqShape_put _ _ hk
  have hq : putQhOn (GF := GF) γ.raft.log γk op γc Q L₀ =
      fun hm L => iprop(grantedRes γ.raft.log γk (apply.withHeader (irrPut op) hm) γc Q L₀ L ∗
        grantOutCap γk (apply.withHeader (irrPut op) hm) 0 γc L) := rfl
  ihave Hgo := grantIdOwn_nonGrant (GF := GF) γk (irrPut op) (by rw [hk]; decide)
  ihave #Hrt := rtLbImpl_of_kind (GF := GF) γk (irrPut op) 0 (by rw [hk]; decide)
  iexists L₀
  isplitr
  · ipureintro; exact Hle
  rw [hq]
  iapply reqPropOkM_true_writeL γ γk Gb (irrPut op) (.put op) Q γc γc 0 L₀ hp hop hs rfl
    $$ [$Hrt $HL₀ $Hau $Hgo]

/-- **A request of a kind the auth layer checks, dispatched to an outcome other than its
rejection, was granted** at the committed log before its entry (`grantedAt`, the lease part
included): the auth layer's verdict is the model's grant there (`modelOutM true`'s tie; auth-lease
S3b: a revocation included). -/
theorem grantedAt_of_dispatched (γk : KVNames) (rq : apply.IRRModel) (L : List EntryModel)
    (lb : mvcc.Log) (o : apply.Outcome) (skip : Bool)
    (hkv : apply.authKVKind (apply.dispatchKind rq) = true) (h0 : rq.leaseRevokeClaim = W64 0)
    (hne : o ≠ .rejected .auth) (hns : o ≠ .rejected .noSpace ∨ apply.cappedRefuses rq = false)
    (h : modelOutM true γk rq L lb (.dispatched o skip)) :
    grantedAt γk rq L := by
  obtain ⟨st, lt, hst, htie⟩ := h
  have hlb : kvModel γk L = lb := by unfold kvModel; rw [hst]
  have hg : kvGrantedL st (mvcc.leaseItemsOf (mvcc.stateAfter lb)) rq :=
    Classical.byContradiction fun hn => by
      rcases (htie.1 hkv h0 o skip rfl).2.1 hn with h | ⟨h, hr⟩
      · exact hne h
      · rcases hns with hns | hns
        · exact hns h
        · rw [hr] at hns; cases hns
  unfold grantedAt; rw [hst, hlb]; exact hg

/-- **An applied write was granted** at the committed log before its entry (`grantedAt`): the
auth layer's verdict is the model's grant there (`modelOutM true`'s tie; auth-lease S3b: at every
kind the auth layer checks, a revocation included). -/
theorem grantedAt_of_applied (γk : KVNames) (rq : apply.IRRModel) (L : List EntryModel)
    (lb log' : mvcc.Log) (skip : Bool)
    (hkv : apply.authKVKind (apply.dispatchKind rq) = true) (h0 : rq.leaseRevokeClaim = W64 0)
    (h : modelOutM true γk rq L lb (.dispatched (.applied log' false) skip)) :
    grantedAt γk rq L :=
  grantedAt_of_dispatched γk rq L lb _ skip hkv h0 (fun h => apply.Outcome.noConfusion h)
    (Or.inl (fun h => apply.Outcome.noConfusion h)) h

/-- An applied outcome without `ErrNoSpace` is the backend's, through any chain (v3rpc
`ClientModel`'s `chainStep_applied_false`, restated where the server needs it). -/
theorem chainStep_applied_backend : ∀ (c : apply.Chain) {rq : apply.IRRModel} {log l : mvcc.Log},
    apply.chainStep apply.backendStep c rq log (.applied l false) →
      apply.backendStep rq log (.applied l false)
  | .backend, _, _, _, h => h
  | .corrupt c, _, _, _, h => by
    simp only [apply.chainStep] at h
    split at h
    · cases h
    · exact chainStep_applied_backend c h
  | .capped c, _, _, _, h => by
    simp only [apply.chainStep] at h
    split at h
    · cases h
    · split at h
      · rcases h with h | h
        · cases h
        · exact chainStep_applied_backend c h
      · exact chainStep_applied_backend c h
  | .auth _ c, _, _, _, h => by
    simp only [apply.chainStep] at h
    split at h
    · rcases h with ⟨-, h⟩ | h
      · cases h
      · exact chainStep_applied_backend c h
    · exact chainStep_applied_backend c h
  | .quota c, _, _, _, h => by
    rcases h with h | ⟨-, l', -, h⟩
    · exact chainStep_applied_backend c h
    · cases h

/-- **A put applied without an error had its lease live at the model's table** (auth-lease S3b,
`EtcdServer.Put.spec`'s `¬ leaseMissing`): the applied outcome is the backend's, a commit of one
change, which the tie's lease exactness excludes at a lease not in the table. -/
theorem leaseLive_of_tie (st : auth.AuthState) (lb : mvcc.Log) (lt : LeaseTable) (op : OpFull)
    (hm : apply.HeaderModel) (c : apply.Chain) (l : mvcc.Log) (skip : Bool)
    (ht : authTie st lb lt (apply.withHeader (irrPut op) hm) (.dispatched (.applied l false) skip))
    (hd : apply.dispatchStep c (apply.withHeader (irrPut op) hm) true lb (.applied l false)) :
    ¬ (kvStateOf lb lt).leaseMissing op.leaseID := by
  have hk : apply.dispatchKind (apply.withHeader (irrPut op) hm) = .put := by
    simp [apply.dispatchKind, apply.withHeader, irrPut, apply.irrEmpty]
  have hput : (apply.withHeader (irrPut op) hm).put = some op := rfl
  rintro ⟨hl0, hdead⟩
  obtain ⟨-, -, hex⟩ := ht (by rw [hk]; rfl) (by rfl) _ _ rfl
  have hb : apply.backendStep (apply.withHeader (irrPut op) hm) lb (.applied l false) := by
    unfold apply.dispatchStep at hd
    rw [hk] at hd
    simp only [apply.preV3Kind, apply.storeKind, Bool.false_eq_true, _root_.false_or,
      ↓reduceIte, true_or] at hd
    exact chainStep_applied_backend c hd
  have hl : l ≠ lb := by
    unfold apply.backendStep at hb
    rw [hk] at hb
    obtain ⟨op', hop', hb⟩ := hb
    rcases hb with ⟨-, h⟩ | ⟨-, -, h⟩ | ⟨-, h⟩
    · cases h
    · cases h
    · cases h
      intro h'
      have := congrArg List.length h'
      simp at this
  rcases hex with hpc | hlx
  · unfold plainCover at hpc
    rw [hk] at hpc
    exact hl0 (hpc.2.2 op hput)
  · unfold apply.leaseExactL at hlx
    rw [hk] at hlx
    exact hl ((hlx op hput).1 ⟨hl0, hdead⟩)

mutual
/-- A plain operation's lease is `0`, live at any table. -/
theorem pathLeaseOk_of_plain (s0 : List EtcdKv) (ids : List w64) :
    ∀ op : TxnOp, txn.opPlain op → txn.PathLeaseOk s0 ids op
  | .get _, _ => trivial
  | .put _ _ _, h => Or.inl h
  | .putIgnVal _ l, h => by simp only [txn.opPlain] at h; subst h; exact Or.inl rfl
  | .putKeep _ _, h => h.elim
  | .delete _, _ => trivial
  | .txn cs ts es, h => by
    simp only [txn.PathLeaseOk]
    split
    · exact pathsLeaseOk_of_plain s0 ids ts h.1
    · exact pathsLeaseOk_of_plain s0 ids es h.2

/-- `pathLeaseOk_of_plain` along a path. -/
theorem pathsLeaseOk_of_plain (s0 : List EtcdKv) (ids : List w64) :
    ∀ ops : List TxnOp, txn.opsPlain ops → txn.PathsLeaseOk s0 ids ops
  | [], _ => trivial
  | op :: ops, h => ⟨pathLeaseOk_of_plain s0 ids op h.1, pathsLeaseOk_of_plain s0 ids ops h.2⟩
end

/-- A plain transaction's executed path names lease `0` only. -/
theorem txnPathsLeaseOk_of_plain (s0 : List EtcdKv) (ids : List w64) (t : TxnModel) (b : Bool)
    (h : txn.txnPlain t) : txn.PathsLeaseOk s0 ids (t.branch b) := by
  unfold TxnModel.branch
  cases b
  · exact pathsLeaseOk_of_plain s0 ids _ h.2
  · exact pathsLeaseOk_of_plain s0 ids _ h.1

/-- **A transaction that committed had its executed path's leases live at the model's table**
(auth-lease S3b D7, `txnAppliedOk`'s liveness): the tie's lease exactness, or every lease `0` when
the request has no lease part. -/
theorem txnLeaseLive_of_tie (st : auth.AuthState) (lb : mvcc.Log) (lt : LeaseTable)
    (tw : txn.TxnModelW) (hm : apply.HeaderModel) (o : apply.Outcome) (skip : Bool)
    (ht : authTie st lb lt (apply.withHeader (irrTxn tw) hm) (.dispatched o skip))
    (hne : o.logAfter lb ≠ lb) :
    txn.PathsLeaseOk (mvcc.stateAfter lb) lt.ids
      (tw.toModel.branch (txn.txnOk (mvcc.stateAfter lb) tw.toModel)) := by
  have hk : apply.dispatchKind (apply.withHeader (irrTxn tw) hm) = .txn := by
    simp [apply.dispatchKind, apply.withHeader, irrTxn, apply.irrEmpty]
  have htx : (apply.withHeader (irrTxn tw) hm).txn = some tw.toModel := by
    simp [apply.withHeader, irrTxn_txn]
  obtain ⟨-, -, hex⟩ := ht (by rw [hk]; rfl) (by rfl) _ _ rfl
  rcases hex with hpc | hlx
  · unfold plainCover at hpc
    rw [hk] at hpc
    exact txn.pathsLeaseOk_plainK _ _ _ (txn.txnPlainK_branch _ _ (hpc.2.2.1 _ htx))
  · unfold apply.leaseExactL at hlx
    rw [hk] at hlx
    exact (hlx _ htx).1 hne

/-- **A KV write applied without an error was granted, so its client's result is there** (the
mode-`on` success): the apply thread's outcome `.applied` is not the auth layer's rejection, so the
model's auth state the entry met grants it (`authTie`), and `grantedRes` gives the result at the
state of the log the entry met, with the model's table (auth-lease S3b: the table returned). -/
theorem grantedRes_applied (γl : GName) (γk : KVNames) (rq : apply.IRRModel) (γc : GName)
    (Q : KVState → IProp GF) (L₀ L : List EntryModel) (lb log' : mvcc.Log) (skip : Bool)
    (hkv : apply.authKVKind (apply.dispatchKind rq) = true) (h0 : rq.leaseRevokeClaim = W64 0)
    (h : modelOutM true γk rq L lb (.dispatched (.applied log' false) skip)) :
    grantedRes (GF := GF) γl γk rq γc Q L₀ L ⊢
      ⌜γk.lm = .none → kvLeases γk L = []⌝ ∗
        kvRes γc Q (kvStateOf lb (kvLeases γk L)) := by
  have hga := grantedAt_of_applied γk rq L lb log' skip hkv h0 h
  obtain ⟨st, lt, hst, -, hcap⟩ := h
  -- (#89 step 3 P3, b4) an applied write was not capped
  have hnc : ¬ cappedAt γk rq L := fun hc => by have := hcap hc _ _ rfl; cases this
  have hlb : kvModel γk L = lb := by unfold kvModel; rw [hst]
  unfold grantedRes
  rw [hlb]
  iintro (⟨%Hg, H⟩ | ⟨%Hn, -⟩ | %Hn)
  · iframe H
    ipureintro; exact Hg.2.2
  · exact absurd hga Hn
  · exact absurd Hn hnc

/-- `modelOutM` gives the model's log at `L` (`kvModel`), in both modes. -/
theorem modelOutM_kvModel (on : Bool) (γk : KVNames) (rq : apply.IRRModel) (L : List EntryModel)
    (lb : mvcc.Log) (out : apply.ApplyOut) (h : modelOutM on γk rq L lb out) : kvModel γk L = lb := by
  cases on <;>
  · obtain ⟨st, lt, hst, -⟩ := h
    unfold kvModel; rw [hst]

/-- The table `modelOutM` names is the model's (`kvLeases`), in both modes (#90, 2026-12-08). -/
theorem modelOutM_true_table {on : Bool} (γk : KVNames) (rq : apply.IRRModel) (L : List EntryModel)
    (lb : mvcc.Log) (out : apply.ApplyOut) (h : modelOutM on γk rq L lb out) :
    authTie (kvAuth γk L) lb (kvLeases γk L) rq out := by
  obtain ⟨st, lt, hst, htie⟩ : ∃ st lt, kvFold γk L = (st, lb, lt) ∧ authTie st lb lt rq out := by
    cases on <;> (obtain ⟨st, lt, a, b, -⟩ := h; exact ⟨st, lt, a, b⟩)
  have h1 : kvAuth γk L = st := by unfold kvAuth; rw [hst]
  have h2 : kvLeases γk L = lt := by unfold kvLeases; rw [hst]
  rw [h1, h2]; exact htie


/-- A put's permission at a binding admitting more is one at a binding admitting less
(`Gb' ⊢ Gb`: the server's header bound, `hdrBoundM`, is a token's, `hdrBoundT`). -/
theorem putPermitOn_mono (γ : ServerRaftNames) (γk : KVNames) (Gb Gb' : apply.HeaderModel → IProp GF)
    (op : OpFull) (Q : KVState → IProp GF) (hb : ∀ hm, Gb' hm ⊢ Gb hm) :
    putPermitOn (GF := GF) γ γk Gb op Q ⊢ putPermitOn γ γk Gb' op Q := by
  unfold putPermitOn
  iintro ⟨%Hlk, %L₀, #HL₀, Hau⟩
  isplitr
  · ipureintro; exact Hlk
  iexists L₀
  iframe HL₀
  ihave Hau := kvAu1G_mono γk _ _ (writeGrantG γk Gb' (irrPut op) L₀) Q
    (fun σ => writeGrantG_mono γk Gb Gb' _ L₀ σ hb) $$ Hau
  iexact Hau

/-- `grantedRes_applied` for a put. -/
theorem putQhOn_res (γl : GName) (γk : KVNames) (op : OpFull) (γc : GName) (Q : KVState → IProp GF)
    (L₀ : List EntryModel)
    (hm : apply.HeaderModel) (L : List EntryModel) (lb log' : mvcc.Log) (skip : Bool)
    (h : modelOutM true γk (apply.withHeader (irrPut op) hm) L lb
      (.dispatched (.applied log' false) skip)) :
    putQhOn (GF := GF) γl γk op γc Q L₀ hm L ⊢
      ⌜γk.lm = .none → kvLeases γk L = []⌝ ∗
        kvRes γc Q (kvStateOf lb (kvLeases γk L)) :=
  sep_elim_left.trans (grantedRes_applied γl γk _ γc Q L₀ L lb log' skip
    (by rw [dispatchKind_withHeader, irrPut_kind]; rfl) (by rfl) h)

/-- **A put's result at a dispatched outcome other than the auth layer's rejection** (kvscw P3,
#84; `putQhOn_res` at any such outcome): granted (`grantedAt_of_dispatched`), so the client's result
is at the state of the log the entry met, with the model's table. -/
theorem putQhOn_disp (γl : GName) (γk : KVNames) (op : OpFull) (γc : GName) (Q : KVState → IProp GF)
    (L₀ : List EntryModel)
    (hm : apply.HeaderModel) (L : List EntryModel) (lb : mvcc.Log) (o : apply.Outcome) (skip : Bool)
    (hne : o ≠ .rejected .auth) (hns : o ≠ .rejected .noSpace)
    (h : modelOutM true γk (apply.withHeader (irrPut op) hm) L lb (.dispatched o skip)) :
    putQhOn (GF := GF) γl γk op γc Q L₀ hm L ⊢ kvRes γc Q (kvStateOf lb (kvLeases γk L)) := by
  have hga := grantedAt_of_dispatched γk _ L lb o skip
    (by rw [dispatchKind_withHeader, irrPut_kind]; rfl)
    (by first | rfl | simp [apply.withHeader, irrPut, irrTxn, apply.irrEmpty]) hne (Or.inl hns) h
  obtain ⟨st, lt, hst, -, hcap⟩ := h
  -- (#89 step 3 P3, b4) not refused for space, so not capped
  have hnc := fun hc => hns (hcap hc o skip rfl)
  have hlb : kvModel γk L = lb := by unfold kvModel; rw [hst]
  unfold putQhOn grantedRes
  rw [hlb]
  iintro ⟨(⟨-, H⟩ | ⟨%Hn, -⟩ | %Hn), -⟩
  · iexact H
  · exact absurd hga Hn
  · exact absurd Hn hnc

/-- A rejection by the backend is the backend's, through any chain (as `chainStep_applied_backend`). -/
theorem chainStep_rejected_backend : ∀ (c : apply.Chain) {rq : apply.IRRModel} {log : mvcc.Log},
    apply.chainStep apply.backendStep c rq log (.rejected .backend) →
      apply.backendStep rq log (.rejected .backend)
  | .backend, _, _, h => h
  | .corrupt c, _, _, h => by
    simp only [apply.chainStep] at h
    split at h
    · cases h
    · exact chainStep_rejected_backend c h
  | .capped c, _, _, h => by
    simp only [apply.chainStep] at h
    split at h
    · cases h
    · split at h
      · rcases h with h | h
        · cases h
        · exact chainStep_rejected_backend c h
      · exact chainStep_rejected_backend c h
  | .auth _ c, _, _, h => by
    simp only [apply.chainStep] at h
    split at h
    · rcases h with ⟨-, h⟩ | h
      · cases h
      · exact chainStep_rejected_backend c h
    · exact chainStep_rejected_backend c h
  | .quota c, _, _, h => by
    rcases h with h | ⟨-, l', -, h⟩
    · exact chainStep_rejected_backend c h
    · cases h

/-- A rejection as not the primary is the backend's, through any chain (no chain layer rejects so). -/
theorem chainStep_rejected_notPrimary : ∀ (c : apply.Chain) {rq : apply.IRRModel} {log : mvcc.Log},
    apply.chainStep apply.backendStep c rq log (.rejected .notPrimary) →
      apply.backendStep rq log (.rejected .notPrimary)
  | .backend, _, _, h => h
  | .corrupt c, _, _, h => by
    simp only [apply.chainStep] at h
    split at h
    · cases h
    · exact chainStep_rejected_notPrimary c h
  | .capped c, _, _, h => by
    simp only [apply.chainStep] at h
    split at h
    · cases h
    · split at h
      · rcases h with h | h
        · cases h
        · exact chainStep_rejected_notPrimary c h
      · exact chainStep_rejected_notPrimary c h
  | .auth _ c, _, _, h => by
    simp only [apply.chainStep] at h
    split at h
    · rcases h with ⟨-, h⟩ | h
      · cases h
      · exact chainStep_rejected_notPrimary c h
    · exact chainStep_rejected_notPrimary c h
  | .quota c, _, _, h => by
    rcases h with h | ⟨-, l', -, h⟩
    · exact chainStep_rejected_notPrimary c h
    · cases h

/-- **What a put's apply error says of its update** (kvscw P3, #84, 2026-12-05): at lease `0`, if
the error is `etcdserver/errors.ErrKeyNotFound`'s, the client's update fired at a state where the put
is refused (`putRefusedAt`), with its result `Q` there. -/
def putRefusedRes (op : OpFull) (Q : KVState → IProp GF) (err : GoInterface) : IProp GF :=
  iprop(⌜op.leaseID = W64 0⌝ →
    txn.errVarIs go_etcd_io.etcd.server.v3.etcdserver.errors.ErrKeyNotFound err -∗
      ∃ σ : KVState, Q σ ∗ ⌜putRefusedAt op σ⌝)

/-- `putRefusedRes` of an error other than `ErrKeyNotFound`'s holds vacuously. -/
theorem putRefusedRes_ne (op : OpFull) (Q : KVState → IProp GF) (err kn : GoInterface)
    (hne : err ≠ kn) :
    (globalAddr go_etcd_io.etcd.server.v3.etcdserver.errors.ErrKeyNotFound ↦□ kn : IProp GF) ⊢
      putRefusedRes op Q err := by
  iintro #Hkn
  iunfold putRefusedRes
  iintro %_ #He
  iunfold txn.errVarIs at He
  icases He with ⟨%e, #He, %Hee⟩
  icombine Hkn He gives %h
  exact absurd (Hee.trans h.symm) hne

open Iris.ProofMode in
/-- **A put applied with `ErrKeyNotFound`'s error** (kvscw P3, #84): at lease `0`, the backend
rejected it (the corrupt and capped appliers' errors, the auth package's and the quota's
`ErrNoSpace` are other errors: their message cells), so it is a flagged put of a key missing at the
log the entry met (`backendStep`), whose model at the committed prefix `L` the proposer learnt
(`modelOutM`), with the proposal's result `Q' L`. -/
theorem putKn_of_appliedErrM (on : Bool) (E : apply.AEnv GF) (ρ : ReqNames) (op : OpFull)
    (hm : apply.HeaderModel) (F : mvcc.Log) (err : GoInterface) (Q' : List EntryModel → IProp GF)
    (kn : GoInterface) (hl0 : op.leaseID = W64 0) (hk : err = kn) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ⊢
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors -∗
      (globalAddr go_etcd_io.etcd.server.v3.etcdserver.errors.ErrKeyNotFound ↦□ kn : IProp GF) -∗
      appliedErrM on E ρ (apply.withHeader (irrPut op) hm) F err Q' -∗
      ∃ (L : List EntryModel) (lb : mvcc.Log) (skip : Bool), □ Q' L ∗
        ⌜modelOutM on ρ.kv (apply.withHeader (irrPut op) hm) L lb
            (.dispatched (.rejected .backend) skip) ∧
          txn.needsPrev op = true ∧ mvcc.findKey op.key (mvcc.stateAfter lb) = none⌝ := by
  iintro #Pa #Pe #Hkn H
  subst hk
  ihave #CK := errKeyNotFound_cell $$ Pe
  ihave %Hkn0 : ⌜err ≠ GoInterface.nil⌝ $$ []
  · iunfold EtcdGrove.errVarCell at CK
    icases CK with ⟨%xk, #HK, -⟩
    icombine Hkn HK gives %h
    ipureintro; rw [h]; nofun
  have Hk : apply.dispatchKind (apply.withHeader (irrPut op) hm) = .put := by
    rw [dispatchKind_withHeader, irrPut_kind]
  iunfold appliedErrM at H
  icases H with ⟨%ar, %v, %L, #Hv, %He, -, Hr, #HQ, -⟩
  iunfold resultIsM at Hr
  icases Hr with ⟨%Hnn, %y, %y', %out, %Hs, %Hao, Hres, -⟩
  obtain ⟨Hstep, -, -, Hmo⟩ := Hs
  replace Hstep := apply.applyStep_of_Cl (apply.not_claimSkips_kind (by rw [Hk]; decide)) Hstep
  rcases out with _ | _ | ⟨o, skip⟩
  · simp only [apply.applyResultIs]
    icases Hres with %h
    exact absurd h Hnn
  · exfalso
    have h1 := Hstep.1
    simp [apply.needAdminPermission, apply.withHeader, irrPut, apply.irrEmpty] at h1
  simp only [apply.applyResultIs, apply.dispatchResult, _root_.or_true, ↓reduceIte]
  icases Hres with ⟨-, %v', #Hv', Hans, -⟩
  icombine Hv Hv' gives %hvv
  subst hvv
  iunfold apply.dispatchAnswer at Hans
  rw [Hk]
  icases Hans with ⟨%op', %r, %Hop, Hpo⟩
  obtain ⟨Hop', -⟩ := Hop
  simp [apply.withHeader, irrPut] at Hop'
  subst Hop'
  rw [He]
  rcases o with k | ⟨l, ns⟩
  · simp only [apply.putAnswerIs, apply.putOutcomeIs]
    icases Hpo with ⟨-, Hrj⟩
    cases k with
    | corrupt =>
      simp only [apply.rejErrIs]
      iunfold txn.errVarIs at Hrj
      icases Hrj with ⟨%e, #Hc, %Hee⟩
      ihave %h := errorsVar_ne_keyNotFound _ go!"etcdserver: corrupt cluster"
        (by unfold go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs; mem_tac) (by decide) _ _
        $$ Pe Hc Hkn
      exact absurd Hee.symm h
    | noSpace =>
      simp only [apply.rejErrIs]
      iunfold txn.errVarIs at Hrj
      icases Hrj with ⟨%e, #Hc, %Hee⟩
      ihave %h := errorsVar_ne_keyNotFound _ go!"etcdserver: no space"
        (by unfold go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs; mem_tac) (by decide) _ _
        $$ Pe Hc Hkn
      exact absurd Hee.symm h
    | auth =>
      simp only [apply.rejErrIs]
      icases Hrj with ⟨%Hn, #Ha⟩
      iunfold authApplyErrIs at Ha
      icases Ha with ⟨-, #Ha⟩
      ihave %h := authErrVarIs_ne_keyNotFound _ _ Hn $$ Pa Pe Hkn Ha
      exact absurd rfl h
    | notPrimary =>
      exfalso
      have hd := Hstep.2.1
      unfold apply.dispatchStep at hd
      rw [Hk] at hd
      simp only [apply.preV3Kind, apply.storeKind] at hd
      simp at hd
      have hb := chainStep_rejected_notPrimary _ hd
      unfold apply.backendStep at hb
      rw [Hk] at hb
      simp at hb
    | backend =>
      have hd := Hstep.2.1
      unfold apply.dispatchStep at hd
      rw [Hk] at hd
      simp only [apply.preV3Kind, apply.storeKind] at hd
      simp at hd
      have hb := chainStep_rejected_backend _ hd
      unfold apply.backendStep at hb
      rw [Hk] at hb
      obtain ⟨op'', hop, hb⟩ := hb
      simp [apply.withHeader, irrPut] at hop
      subst hop
      iexists L, y.log, skip
      iframe HQ
      ipureintro
      refine ⟨Hmo, ?_⟩
      rcases hb with ⟨hl, -⟩ | ⟨h1, h2, -⟩ | ⟨-, h⟩
      · exact absurd hl0 hl
      · exact ⟨h1, h2⟩
      · cases h
  · simp only [apply.putAnswerIs, apply.putOutcomeIs, apply.noSpaceErrIs]
    icases Hpo with ⟨⟨-, Hns⟩, -⟩
    cases ns
    · simp only [Bool.false_eq_true, ↓reduceIte]
      icases Hns with %h
      exact absurd h Hkn0
    · simp only [↓reduceIte]
      iunfold txn.errVarIs at Hns
      icases Hns with ⟨%e, #Hc, %Hee⟩
      ihave %h := errorsVar_ne_keyNotFound _ go!"etcdserver: no space"
        (by unfold go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs; mem_tac) (by decide) _ _
        $$ Pe Hc Hkn
      exact absurd Hee.symm h

open Iris.ProofMode in
/-- **A put's apply error with what it says of the update** (kvscw P3, #84): from `appliedErrM`
at the proposal's result `Q'`, whose value at a committed prefix where the backend rejected the put
is the client's result `Q` at the token `γc` (`hQ`), with the token and a later credit:
`appliedErr`, and `putRefusedRes` (`ErrKeyNotFound`'s error at lease `0`: the backend's rejection,
`putKn_of_appliedErrM`, so `Q` at a state where the put is refused). -/
theorem putRefusedRes_intro (on : Bool) (E : apply.AEnv GF) (ρ : ReqNames) (op : OpFull)
    (hm : apply.HeaderModel) (F : mvcc.Log) (err : GoInterface) (Q' : List EntryModel → IProp GF)
    (γc : GName) (Q : KVState → IProp GF)
    (hQ : ∀ L lb skip, modelOutM on ρ.kv (apply.withHeader (irrPut op) hm) L lb
        (.dispatched (.rejected .backend) skip) → ∃ lt, (Q' L ⊢ kvRes γc Q (kvStateOf lb lt))) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ⊢
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors -∗
      appliedErrM on E ρ (apply.withHeader (irrPut op) hm) F err Q' -∗ kvResTok γc -∗ £ 1 ={⊤}=∗
      appliedErr E (apply.withHeader (irrPut op) hm) F err ∗ putRefusedRes op Q err := by
  iintro #Pa #Pe H Htok Hlc
  ihave #CK := errKeyNotFound_cell $$ Pe
  iunfold EtcdGrove.errVarCell at CK
  icases CK with ⟨%xk, #HK, -⟩
  by_cases hk : err = interface.mkOk
      (go.GoType.PointerType _root_.Perennial.errors.errorString.ty) #xk
  · by_cases hl : op.leaseID = W64 0
    · ihave Hp := persistent_entails_left
        (P := iprop(isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ∗
          isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors ∗
          (globalAddr go_etcd_io.etcd.server.v3.etcdserver.errors.ErrKeyNotFound ↦□
            interface.mkOk (go.GoType.PointerType _root_.Perennial.errors.errorString.ty) #xk :
            IProp GF) ∗
          appliedErrM on E ρ (apply.withHeader (irrPut op) hm) F err Q'))
        (Q := iprop(∃ (L : List EntryModel) (lb : mvcc.Log) (skip : Bool), □ Q' L ∗
          ⌜modelOutM on ρ.kv (apply.withHeader (irrPut op) hm) L lb
              (.dispatched (.rejected .backend) skip) ∧
            txn.needsPrev op = true ∧ mvcc.findKey op.key (mvcc.stateAfter lb) = none⌝))
        (by
          iintro ⟨#Pa, #Pe, #Hkn, H⟩
          iapply putKn_of_appliedErrM on E ρ op hm F err Q' _ hl hk $$ Pa Pe Hkn H) $$ [H]
      · iframe Pa Pe HK H
      icases Hp with ⟨⟨-, -, -, H⟩, ⟨%L, %lb, %skip, #HQ, %Hφ⟩⟩
      obtain ⟨hmo, hnp, hfk⟩ := Hφ
      obtain ⟨lt, hlt⟩ := hQ L lb skip hmo
      ihave #HR := hlt $$ HQ
      imod kvRes_take γc Q _ ⊤ CoPset.subseteq_top $$ HR Htok Hlc with HQ'
      ihave H := appliedErr_of_M _ _ _ _ _ _ (by first | rfl | simp [apply.withHeader, irrPut, irrTxn, apply.irrEmpty]) $$ H
      imodintro
      iframe H
      iunfold putRefusedRes
      iintro %_ -
      iexists _
      iframe HQ'
      ipureintro
      refine ⟨hnp, ?_⟩
      rw [kvStateOf_kvs, hfk]; rfl
    · ihave H := appliedErr_of_M _ _ _ _ _ _ (by first | rfl | simp [apply.withHeader, irrPut, irrTxn, apply.irrEmpty]) $$ H
      imodintro
      iframe H
      iunfold putRefusedRes
      iintro %h
      exact absurd h hl
  · ihave H := appliedErr_of_M _ _ _ _ _ _ (by first | rfl | simp [apply.withHeader, irrPut, irrTxn, apply.irrEmpty]) $$ H
    imodintro
    iframe H
    iapply putRefusedRes_ne op Q err _ hk $$ HK

/-- **What a delete of `op` needs in the mode `on`** (`deletePermit`'s; N1b-1: no longer its key and
range end of the shape `auth.reqShape`; N1b-4: no longer its range end not `"\x00"`). -/
def deletePermitOn (γ : ServerRaftNames) (γk : KVNames) (Gb : apply.HeaderModel → IProp GF)
    (op : OpFull) (Q : KVState → IProp GF) : IProp GF :=
  iprop(∃ L₀ : List EntryModel, srvReqLogLb γ L₀ ∗
      kvAu1G γk (kvOpStep (.deleteRange op)) (writeGrantG γk Gb (irrDeleteRange op) L₀) Q)

/-- **What a put of `op` needs, in the auth mode `on`** (the auth-mode merge's step 5): off,
`putPermit`; on, `putPermitOn` (its key not empty, its update told its grant under the caller's
binding `Gb`). -/
def putPermitM (on : Bool) (γ : ServerRaftNames) (γk : KVNames) (Gb : apply.HeaderModel → IProp GF)
    (op : OpFull) (Q : KVState → IProp GF) : IProp GF :=
  match on with
  | false => putPermit γk op Q
  | true => iprop(∃ G : apply.HeaderModel → IProp GF, grantConv Gb G ∗ putPermitOn γ γk G op Q)

/-- **What a delete of `op` needs, in the auth mode `on`** (`putPermitM`'s). -/
def deletePermitM (on : Bool) (γ : ServerRaftNames) (γk : KVNames)
    (Gb : apply.HeaderModel → IProp GF) (op : OpFull) (Q : KVState → IProp GF) : IProp GF :=
  match on with
  | false => deletePermit γk op Q
  | true => iprop(∃ G : apply.HeaderModel → IProp GF, grantConv Gb G ∗ deletePermitOn γ γk G op Q)

/-- **A delete's result in the mode `on`** (`putQhOn`'s). -/
def deleteQhOn (γl : GName) (γk : KVNames) (op : OpFull) (γc : GName) (Q : KVState → IProp GF) (L₀ : List EntryModel)
    (hm : apply.HeaderModel) (L : List EntryModel) : IProp GF :=
  iprop(grantedRes γl γk (apply.withHeader (irrDeleteRange op) hm) γc Q L₀ L ∗
    grantOutCap γk (apply.withHeader (irrDeleteRange op) hm) 0 γc L)

theorem irrDeleteRange_kind (op : OpFull) :
    apply.dispatchKind (irrDeleteRange op) = .deleteRange := by
  simp [apply.dispatchKind, irrDeleteRange, apply.irrEmpty]

/-- `putPermitOn_mono` for a delete. -/
theorem deletePermitOn_mono (γ : ServerRaftNames) (γk : KVNames)
    (Gb Gb' : apply.HeaderModel → IProp GF) (op : OpFull) (Q : KVState → IProp GF)
    (hb : ∀ hm, Gb' hm ⊢ Gb hm) :
    deletePermitOn (GF := GF) γ γk Gb op Q ⊢ deletePermitOn γ γk Gb' op Q := by
  unfold deletePermitOn
  iintro ⟨%L₀, #HL₀, Hau⟩
  iexists L₀
  iframe HL₀
  ihave Hau := kvAu1G_mono γk _ _ (writeGrantG γk Gb' (irrDeleteRange op) L₀) Q
    (fun σ => writeGrantG_mono γk Gb Gb' _ L₀ σ hb) $$ Hau
  iexact Hau

/-- **A delete's permission in the mode `on` is its proposal's** (`deletePermit_reqPropOk`'s). -/
theorem deletePermitOn_reqPropOk (γ : ServerRaftNames) (γk : KVNames)
    (Gb Gb' : apply.HeaderModel → IProp GF) (op : OpFull) (Q : KVState → IProp GF) (γc : GName)
    (hb : ∀ hm, Gb' hm ⊢ Gb hm) :
    deletePermitOn (GF := GF) γ γk Gb op Q ⊢
      iprop(∃ L₀ : List EntryModel, reqPropOkM true γ γk Gb' (irrDeleteRange op) (deleteQhOn γ.raft.log γk op γc Q L₀)) := by
  unfold deletePermitOn
  iintro ⟨%L₀, #HL₀, Hau⟩
  ihave Hau := kvAu1G_mono γk _ _ (writeGrantG γk Gb' (irrDeleteRange op) L₀) Q
    (fun σ => writeGrantG_mono γk Gb Gb' _ L₀ σ hb) $$ Hau
  have hk := irrDeleteRange_kind op
  have hpl : plainCover (irrDeleteRange op) := by
    unfold plainCover
    rw [hk]
    exact ⟨by simp [apply.noSideEffect, irrDeleteRange, apply.irrEmpty],
      by simp [apply.needAdminPermission, irrDeleteRange, apply.irrEmpty]⟩
  have hp : plainReq (irrDeleteRange op) := ⟨hpl, putgetKind_kv _ (by simp only [hk]; simp)⟩
  have hop : reqKVOp (irrDeleteRange op) = some (.deleteRange op) := by
    unfold reqKVOp; rw [hk]; rfl
  have hs : rqShape .none (irrDeleteRange op) := rqShape_of_plain _ hpl (by rw [hk]; decide)
  have hq : deleteQhOn (GF := GF) γ.raft.log γk op γc Q L₀ =
      fun hm L => iprop(grantedRes γ.raft.log γk (apply.withHeader (irrDeleteRange op) hm) γc Q L₀ L ∗
        grantOutCap γk (apply.withHeader (irrDeleteRange op) hm) 0 γc L) := rfl
  ihave #Hrt := rtLbImpl_of_kind (GF := GF) γk (irrDeleteRange op) 0 (by rw [hk]; decide)
  iexists L₀
  rw [hq]
  iapply reqPropOkM_true_write γ γk Gb' (irrDeleteRange op) (.deleteRange op) Q γc γc 0 L₀ hp hop hs rfl
    $$ [$Hrt $HL₀ $Hau]

/-- **What a writing transaction of `t` needs in the mode `on`** (the auth plan's E3d,
2026-10-27): `txnPermit`'s (N1b-1: no longer every permission the transaction's checks need of the
shape `kvShapeAll`); (auth-lease S3b) plain, or, at the revocable lease mode,
plain but for its puts' leases (`txnPlainL`), the update told the lease part of its grant. -/
def txnPermitOn (γ : ServerRaftNames) (γk : KVNames) (Gb : apply.HeaderModel → IProp GF)
    (t : TxnModel) (Q : KVState → IProp GF) : IProp GF :=
  iprop(⌜(txn.txnPlain t ∨ (γk.lm = .revocable ∧ txnPlainL t)) ∧ txn.txnShape t ∧ txn.txnKeysNodup t⌝ ∗
    ∃ L₀ : List EntryModel, srvReqLogLb γ L₀ ∗
      kvAu1G γk (kvOpStep (.txn t)) (fun σ => iprop(∃ tw : txn.TxnModelW, ⌜tw.toModel = t⌝ ∗
        writeGrantG γk Gb (irrTxn tw) L₀ σ)) Q)

/-- **A writing transaction's result in the mode `on`** (`putQhOn`'s), of the wire transaction
`tw` (E3e). -/
def txnQhOn (γl : GName) (γk : KVNames) (tw : txn.TxnModelW) (γc : GName) (Q : KVState → IProp GF) (L₀ : List EntryModel)
    (hm : apply.HeaderModel) (L : List EntryModel) : IProp GF :=
  iprop(grantedRes γl γk (apply.withHeader (irrTxn tw) hm) γc Q L₀ L ∗
    grantOutCap γk (apply.withHeader (irrTxn tw) hm) 0 γc L)

theorem irrTxn_kind (tw : txn.TxnModelW) : apply.dispatchKind (irrTxn tw) = .txn := by
  simp [apply.dispatchKind, irrTxn, apply.irrEmpty]

/-- **A writing transaction's permission in the mode `on` is its proposal's**
(`txnPermit_reqPropOk`'s), for its wire transaction `tw`. -/
theorem txnPermitOn_reqPropOk (γ : ServerRaftNames) (γk : KVNames)
    (Gb Gb' : apply.HeaderModel → IProp GF) (tw : txn.TxnModelW) (Q : KVState → IProp GF)
    (γc : GName) (hb : ∀ hm, Gb' hm ⊢ Gb hm) (hz : tw.wireOk) :
    txnPermitOn (GF := GF) γ γk Gb tw.toModel Q ⊢
      iprop(∃ L₀ : List EntryModel, reqPropOkM true γ γk Gb' (irrTxn tw) (txnQhOn γ.raft.log γk tw γc Q L₀)) := by
  unfold txnPermitOn
  iintro ⟨%Ht, %L₀, #HL₀, Hau⟩
  -- the grant of this wire transaction is one of `t`'s
  ihave Hau := kvAu1G_mono γk _ _ (writeGrantG γk Gb' (irrTxn tw) L₀) Q
    (fun σ => by
      iintro Hg; iexists tw
      isplitr
      · ipureintro; rfl
      iapply writeGrantG_mono γk Gb Gb' _ L₀ σ hb $$ Hg) $$ Hau
  have hk := irrTxn_kind tw
  have hns : apply.noSideEffect (irrTxn tw) = false := by simp [apply.noSideEffect, irrTxn, apply.irrEmpty]
  have hna : apply.needAdminPermission (irrTxn tw) = false := by
    simp [apply.needAdminPermission, irrTxn, apply.irrEmpty]
  -- a plain transaction, or (auth-lease S3b) one with leased puts at the revocable mode
  have hp : writePropOk γk.lm (irrTxn tw) := by
    rcases Ht.1 with Hp | ⟨Hl, Hp⟩
    · have hpl : plainCover (irrTxn tw) := by
        unfold plainCover
        rw [hk]
        refine ⟨hns, hna, ?_, ?_⟩
        · intro t' h; simp only [irrTxn_txn, Option.some.injEq] at h; subst h
          exact txn.txnPlainK_of_plain _ Hp
        · intro tw' h; simp only [irrTxn, Option.some.injEq] at h; subst h; exact hz
      exact Or.inl (plainReqL_of_plainReq _ _ ⟨hpl, putgetKind_kv _ (by simp only [hk]; simp)⟩)
    · refine Or.inl (Or.inr ⟨Hl, hns, hna, Or.inr ⟨hk, fun t' h => ?_⟩⟩)
      simp only [irrTxn_txn, Option.some.injEq] at h; subst h; exact Hp
  have hop : reqKVOp (irrTxn tw) = some (.txn tw.toModel) := by unfold reqKVOp; rw [hk]; rfl
  have hs : rqShape γk.lm (irrTxn tw) := rqShape_txnL _ _ hk (fun t' h => by
    simp only [irrTxn_txn, Option.some.injEq] at h; subst h; exact Ht.2.1) (fun t' h => by
    simp only [irrTxn_txn, Option.some.injEq] at h; subst h; exact Ht.2.2)
    (fun tw' h => by simp only [irrTxn, Option.some.injEq] at h; subst h; exact hz)
  have hq : txnQhOn (GF := GF) γ.raft.log γk tw γc Q L₀ =
      fun hm L => iprop(grantedRes γ.raft.log γk (apply.withHeader (irrTxn tw) hm) γc Q L₀ L ∗
        grantOutCap γk (apply.withHeader (irrTxn tw) hm) 0 γc L) := rfl
  ihave Hgo := grantIdOwn_nonGrant (GF := GF) γk (irrTxn tw) (by rw [hk]; decide)
  ihave #Hrt := rtLbImpl_of_kind (GF := GF) γk (irrTxn tw) 0 (by rw [hk]; decide)
  iexists L₀
  rw [hq]
  iapply reqPropOkM_true_writeL γ γk Gb' (irrTxn tw) (.txn tw.toModel) Q γc γc 0 L₀ hp hop hs rfl
    $$ [$Hrt $HL₀ $Hau $Hgo]


/-- `putPermitOn_mono` for a writing transaction. -/
theorem txnPermitOn_mono (γ : ServerRaftNames) (γk : KVNames)
    (Gb Gb' : apply.HeaderModel → IProp GF) (t : TxnModel) (Q : KVState → IProp GF)
    (hb : ∀ hm, Gb' hm ⊢ Gb hm) :
    txnPermitOn (GF := GF) γ γk Gb t Q ⊢ txnPermitOn γ γk Gb' t Q := by
  unfold txnPermitOn
  iintro ⟨%Ht, %L₀, #HL₀, Hau⟩
  isplitr
  · ipureintro; exact Ht
  iexists L₀
  iframe HL₀
  ihave Hau := kvAu1G_mono γk _ _ (fun σ => iprop(∃ tw : txn.TxnModelW, ⌜tw.toModel = t⌝ ∗
      writeGrantG γk Gb' (irrTxn tw) L₀ σ)) Q
    (fun σ => by
      iintro ⟨%tw, %htw, Hg⟩
      iexists tw
      isplitr
      · ipureintro; exact htw
      iapply writeGrantG_mono γk Gb Gb' _ L₀ σ hb $$ Hg) $$ Hau
  iexact Hau

/-- **What a writing transaction `t` needs, in the auth mode `on`**: `txnPermit`'s (plain, its shape; auth-lease S3b: at the revocable lease mode, plain but for its puts'
leases, with auth off too since the `Serve_dist`-cone change 1 (a), 2026-12-07), and with auth on
the update told its grant under
the caller's binding `Gb` (`writeGrantG`) at the log `L₀` the caller saw (off, told `spaceOffAt`: `kvToldM`). Off, it is
`txnPermit` (`txnPermitM_false`; back, `txnPermit_of_falseI`, beside the KV invariant: off, a leased
transaction at `.revocable` too, #90 step 2); on, `txnPermitOn` (`txnPermitM_true`).
(kvscw P5, #84, 2026-12-06) Off, a put may also keep the key's lease (`txn.txnPlainK`, coordinator-E's
ruling (ii): keyed to the deployment's auth setting being off); on, as before. -/
def txnPermitMG (on : Bool) (γ : ServerRaftNames) (γk : KVNames) (Gb : apply.HeaderModel → IProp GF)
    (t : TxnModel) (Q : KVState → IProp GF) : IProp GF :=
  iprop(⌜(txn.txnPlain t ∨ (on = false ∧ txn.txnPlainK t) ∨
        (γk.lm = .revocable ∧ txnPlainL t)) ∧
      txn.txnShape t ∧ txn.txnKeysNodup t⌝ ∗
    ∃ L₀ : List EntryModel, srvReqLogLb γ L₀ ∗
      kvAu1G γk (kvOpStep (.txn t)) (kvToldM on γk (.txn t) (fun σ => iprop(∃ tw : txn.TxnModelW,
        ⌜tw.toModel = t⌝ ∗ writeGrantG γk Gb (irrTxn tw) L₀ σ))) Q)

/-- `txnPermitMG` at some binding `G` the caller's `Gb` converts to (`grantConv`, #92 7730059901; off,
the binding is not read: `G := Gb`). -/
def txnPermitM (on : Bool) (γ : ServerRaftNames) (γk : KVNames) (Gb : apply.HeaderModel → IProp GF)
    (t : TxnModel) (Q : KVState → IProp GF) : IProp GF :=
  iprop(∃ G : apply.HeaderModel → IProp GF, grantConv Gb G ∗ txnPermitMG on γ γk G t Q)

/-- Off, `txnPermit` gives `txnPermitM` (the grant's gate is vacuous). -/
theorem txnPermitM_false (γ : ServerRaftNames) (γk : KVNames) (Gb : apply.HeaderModel → IProp GF)
    (t : TxnModel) (Q : KVState → IProp GF) :
    txnPermit (GF := GF) γk t Q ⊢ |==> txnPermitM false γ γk Gb t Q := by
  unfold txnPermit txnPermitM txnPermitMG kvOpAu1S
  iintro ⟨%Ht, Hau⟩
  imod srvReqLogLb_nil γ with #HL
  imodintro
  iexists Gb
  isplitr
  · iapply grantConv_refl
  isplitr
  · ipureintro
    exact ⟨Ht.1.elim (fun h => Or.inr (Or.inl ⟨rfl, h⟩)) (fun h => Or.inr (Or.inr h)), Ht.2⟩
  iexists []
  iframe HL
  iexact Hau

/-- Off, `txnPermitM` gives `txnPermit` (the committer supplies the vacuous gate; #90 step 2, ledger
2026-12-08: a leased transaction at the revocable mode as well, both admitting it). -/
theorem txnPermit_of_false (γ : ServerRaftNames) (γk : KVNames) (Gb : apply.HeaderModel → IProp GF)
    (t : TxnModel) (Q : KVState → IProp GF) :
    txnPermitM (GF := GF) false γ γk Gb t Q ⊢ txnPermit γk t Q := by
  unfold txnPermit txnPermitM txnPermitMG kvOpAu1S
  iintro ⟨%G, -, %Ht, %L₀, -, Hau⟩
  isplitr
  · ipureintro
    exact ⟨Ht.1.elim (fun h => Or.inl (txn.txnPlainK_of_plain _ h))
      (fun h => h.elim (fun h => Or.inl h.2) Or.inr), Ht.2⟩
  iexact Hau

/-- **Off, `txnPermitM` gives `txnPermit`, beside the KV invariant** (the `Serve_dist`-cone change 1
(a), 2026-12-07): `txnPermit_of_false` (#90 step 2, ledger 2026-12-08, ported from `lease-kvswitch`: the
auth-off log admits a leased transaction at the revocable mode, so `txnPermit` does too; until then a leased one
was refuted by the share invariant, `kvAu1G_lg`). The invariant is no longer read. -/
theorem txnPermit_of_falseI (γ : ServerRaftNames) (γk : KVNames) (on : Bool) (_hau : γk.au = on) (hoff : on = false)
    (Gb : apply.HeaderModel → IProp GF)
    (t : TxnModel) (Q : KVState → IProp GF) (E : CoPset) (_hE : ⊤ \ ↑srvRaftN ⊆ E) :
    ⊢ kvInv (GF := GF) γ γk -∗ txnPermitM on γ γk Gb t Q ={E}=∗ txnPermit γk t Q := by
  subst hoff
  iintro - H
  imodintro
  iapply txnPermit_of_false γ γk Gb t Q $$ H

/-- The KV invariant, from a server seen as a proposer. -/
theorem isServerReqM_kvInv (au : Bool) (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) :
    isServerReqM (GF := GF) au s E ρ ⊢ kvInv ρ.raft ρ.kv := by
  iintro #H
  iunfold isServerReqM at H
  icases H with ⟨⟨%v, #Hf⟩, -, -⟩
  iunfold srvReqFieldsAtM at Hf
  icases Hf with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, #Hkv, -⟩
  iexact Hkv

/-- **At the lease mode `none`, a requested log's lease table is empty, from a server seen as a proposer
with auth off** (#90, 2026-12-07: the guard `lm = .none → lt = []` of the auth-off write results, now at
the model's whole state; `kv_log_plain`, `kvLeases_plain_none`). -/
theorem isServerReq_leases_none (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (L : List EntryModel) :
    ⊢ isServerReq (GF := GF) s E ρ -∗ srvRLogLb ρ.raft L ={⊤}=∗
      ⌜ρ.kv.lm = .none → kvLeases ρ.kv L = []⌝ := by
  iintro #H #HL
  ihave ⟨%v, #Hf⟩ := isServerReq_fields s E ρ $$ H
  iunfold srvReqFieldsAt at Hf
  icases Hf with ⟨-, -, -, -, #Hrn, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, #Hkv, -⟩
  iunfold srvRaftNode at Hrn
  icases Hrn with ⟨%n, -, #Hrp⟩
  iunfold raftPropose at Hrp
  icases Hrp with ⟨%ni, -, #HrI, -⟩
  imod kv_log_plain ρ.raft ρ.kv L $$ Hkv HrI HL with %Hpc
  imodintro; ipureintro
  intro hlm
  exact kvLeases_plain_none _ _ (hlm ▸ Hpc.1)

/-- **At the lease mode `none`, a requested log's lease table is empty, from a server seen as a proposer**
(`isServerReq_leases_none`'s over the one `kvInv`, either auth mode; #90, ported from `lease-kvswitch`:
`kv_log_plain_on`, `kvLeasesOn_none`). -/
theorem isServerReqM_leases_none (au : Bool) (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (L : List EntryModel) :
    ⊢ isServerReqM (GF := GF) au s E ρ -∗ srvRLogLb ρ.raft L ={⊤}=∗
      ⌜ρ.kv.lm = .none → kvLeases ρ.kv L = []⌝ := by
  iintro #H #HL
  iunfold isServerReqM at H
  icases H with ⟨⟨%v, #Hf⟩, -, -⟩
  iunfold srvReqFieldsAtM at Hf
  icases Hf with ⟨-, -, -, -, #Hrn, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, #Hkv, -⟩
  iunfold srvRaftNode at Hrn
  icases Hrn with ⟨%n, -, #Hrp⟩
  iunfold raftPropose at Hrp
  icases Hrp with ⟨%ni, -, #HrI, -⟩
  imod kv_log_plain_on ρ.raft ρ.kv L $$ Hkv HrI HL with %Hpc
  imodintro; ipureintro
  intro hlm
  exact kvLeasesOn_none _ _ (hlm ▸ Hpc.1)

/-- On, `txnPermitMG` is `txnPermitOn`. -/
theorem txnPermitMG_on (on : Bool) (hon : on = true) (γ : ServerRaftNames) (γk : KVNames)
    (Gb : apply.HeaderModel → IProp GF) (t : TxnModel) (Q : KVState → IProp GF) :
    txnPermitMG (GF := GF) on γ γk Gb t Q ⊣⊢ txnPermitOn γ γk Gb t Q := by
  subst hon
  unfold txnPermitMG txnPermitOn
  constructor
  · iintro ⟨%Ht, %L₀, #HL₀, Hau⟩
    isplitr
    · ipureintro
      refine ⟨?_, Ht.2⟩
      rcases Ht.1 with h | ⟨h, -⟩ | h
      · exact Or.inl h
      · cases h
      · exact Or.inr h
    iexists L₀
    iframe HL₀
    iexact Hau
  · iintro ⟨%Ht, %L₀, #HL₀, Hau⟩
    isplitr
    · ipureintro
      refine ⟨?_, Ht.2⟩
      rcases Ht.1 with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
    iexists L₀
    iframe HL₀
    iexact Hau

/-- On, `txnPermitM` is `txnPermitOn` at a converted binding. -/
theorem txnPermitM_true (γ : ServerRaftNames) (γk : KVNames) (Gb : apply.HeaderModel → IProp GF)
    (t : TxnModel) (Q : KVState → IProp GF) :
    txnPermitM (GF := GF) true γ γk Gb t Q ⊣⊢
      ∃ G : apply.HeaderModel → IProp GF, grantConv Gb G ∗ txnPermitOn γ γk G t Q := by
  unfold txnPermitM
  constructor
  · iintro ⟨%G, #Hc, H⟩
    iexists G
    iframe Hc
    iapply (txnPermitMG_on _ rfl γ γk G t Q).1 $$ H
  · iintro ⟨%G, #Hc, H⟩
    iexists G
    iframe Hc
    iapply (txnPermitMG_on _ rfl γ γk G t Q).2 $$ H

/-- **A write permit under a conversion** (#92 7730059901): a permit at `G` with a conversion from `Gb` to `G`
is one at `Gb` (off, the binding is not read). -/
theorem putPermitM_conv (on : Bool) (γ : ServerRaftNames) (γk : KVNames) (Gb G : apply.HeaderModel → IProp GF)
    (op : OpFull) (Q : KVState → IProp GF) :
    grantConv (GF := GF) Gb G ∗ putPermitM on γ γk G op Q ⊢ putPermitM on γ γk Gb op Q := by
  cases on
  · unfold putPermitM; iintro ⟨-, H⟩; iexact H
  · unfold putPermitM
    iintro ⟨#Hc, %G', #Hc', H⟩
    iexists G'
    iframe H
    iapply grantConv_trans Gb G G'
    iframe Hc Hc'

theorem deletePermitM_conv (on : Bool) (γ : ServerRaftNames) (γk : KVNames) (Gb G : apply.HeaderModel → IProp GF)
    (op : OpFull) (Q : KVState → IProp GF) :
    grantConv (GF := GF) Gb G ∗ deletePermitM on γ γk G op Q ⊢ deletePermitM on γ γk Gb op Q := by
  cases on
  · unfold deletePermitM; iintro ⟨-, H⟩; iexact H
  · unfold deletePermitM
    iintro ⟨#Hc, %G', #Hc', H⟩
    iexists G'
    iframe H
    iapply grantConv_trans Gb G G'
    iframe Hc Hc'

theorem txnPermitM_conv (on : Bool) (γ : ServerRaftNames) (γk : KVNames) (Gb G : apply.HeaderModel → IProp GF)
    (t : TxnModel) (Q : KVState → IProp GF) :
    grantConv (GF := GF) Gb G ∗ txnPermitM on γ γk G t Q ⊢ txnPermitM on γ γk Gb t Q := by
  unfold txnPermitM
  iintro ⟨#Hc, %G', #Hc', H⟩
  iexists G'
  iframe H
  iapply grantConv_trans Gb G G'
  iframe Hc Hc'

/-- **An on-permit is its proposal's permission**, at a lower bound of the requested log extending the caller's `L₁`
(`putPermitOn_reqPropOk` at the permit's converted binding). -/
theorem putPermitM_reqPropOk_on (on : Bool) (hon : on = true) (γ : ServerRaftNames) (γk : KVNames)
    (Gb : apply.HeaderModel → IProp GF) (op : OpFull) (Q : KVState → IProp GF) (γc : GName)
    (L₁ : List EntryModel) :
    srvReqLogLb γ L₁ ∗ putPermitM (GF := GF) on γ γk Gb op Q ⊢
      iprop(∃ L₀ : List EntryModel, ⌜L₁ <+: L₀⌝ ∗
        reqPropOkMC on γ γk Gb (irrPut op) (putQhOn γ.raft.log γk op γc Q L₀)) := by
  subst hon
  unfold putPermitM
  iintro ⟨#HL₁, %G, #Hc, H⟩
  ihave ⟨%L₀, %Hle, H⟩ := putPermitOn_reqPropOk γ γk G op Q γc L₁ $$ [$HL₁ $H]
  iexists L₀
  isplitr
  · ipureintro; exact Hle
  iapply reqPropOkMC_of_conv _ γ γk Gb G
  iframe Hc H

theorem deletePermitM_reqPropOk_on (on : Bool) (hon : on = true) (γ : ServerRaftNames) (γk : KVNames)
    (Gb : apply.HeaderModel → IProp GF) (op : OpFull) (Q : KVState → IProp GF) (γc : GName) :
    deletePermitM (GF := GF) on γ γk Gb op Q ⊢
      iprop(∃ L₀ : List EntryModel, reqPropOkMC on γ γk Gb (irrDeleteRange op) (deleteQhOn γ.raft.log γk op γc Q L₀)) := by
  subst hon
  unfold deletePermitM
  iintro ⟨%G, #Hc, H⟩
  ihave ⟨%L₀, H⟩ := deletePermitOn_reqPropOk γ γk G G op Q γc (fun _ => BIBase.Entails.rfl) $$ H
  iexists L₀
  iapply reqPropOkMC_of_conv _ γ γk Gb G
  iframe Hc H

/-- Today's on-permits are permits (`G := Gb`). -/
theorem putPermitM_intro_on (on : Bool) (hon : on = true) (γ : ServerRaftNames) (γk : KVNames)
    (Gb : apply.HeaderModel → IProp GF) (op : OpFull) (Q : KVState → IProp GF) :
    putPermitOn (GF := GF) γ γk Gb op Q ⊢ putPermitM on γ γk Gb op Q := by
  subst hon
  unfold putPermitM
  iintro H
  iexists Gb
  iframe H
  iapply grantConv_refl

theorem deletePermitM_intro_on (on : Bool) (hon : on = true) (γ : ServerRaftNames) (γk : KVNames)
    (Gb : apply.HeaderModel → IProp GF) (op : OpFull) (Q : KVState → IProp GF) :
    deletePermitOn (GF := GF) γ γk Gb op Q ⊢ deletePermitM on γ γk Gb op Q := by
  subst hon
  unfold deletePermitM
  iintro H
  iexists Gb
  iframe H
  iapply grantConv_refl

theorem txnPermitM_intro_on (on : Bool) (hon : on = true) (γ : ServerRaftNames) (γk : KVNames)
    (Gb : apply.HeaderModel → IProp GF) (t : TxnModel) (Q : KVState → IProp GF) :
    txnPermitOn (GF := GF) γ γk Gb t Q ⊢ txnPermitM on γ γk Gb t Q := by
  subst hon
  iintro H
  iapply (txnPermitM_true γ γk Gb t Q).2
  iexists Gb
  iframe H
  iapply grantConv_refl

/-- `grantedRes_applied` for a writing transaction. -/
theorem txnQhOn_res (γl : GName) (γk : KVNames) (tw : txn.TxnModelW) (γc : GName) (Q : KVState → IProp GF)
    (L₀ : List EntryModel)
    (hm : apply.HeaderModel) (L : List EntryModel) (lb log' : mvcc.Log) (skip : Bool)
    (h : modelOutM true γk (apply.withHeader (irrTxn tw) hm) L lb
      (.dispatched (.applied log' false) skip)) :
    txnQhOn (GF := GF) γl γk tw γc Q L₀ hm L ⊢
      ⌜γk.lm = .none → kvLeases γk L = []⌝ ∗
        kvRes γc Q (kvStateOf lb (kvLeases γk L)) :=
  sep_elim_left.trans (grantedRes_applied γl γk _ γc Q L₀ L lb log' skip
    (by rw [dispatchKind_withHeader, irrTxn_kind]; rfl) (by rfl) h)

/-- `putQhOn_disp` for a transaction. -/
theorem txnQhOn_disp (γl : GName) (γk : KVNames) (tw : txn.TxnModelW) (γc : GName) (Q : KVState → IProp GF)
    (L₀ : List EntryModel)
    (hm : apply.HeaderModel) (L : List EntryModel) (lb : mvcc.Log) (o : apply.Outcome) (skip : Bool)
    (hne : o ≠ .rejected .auth) (hns : o ≠ .rejected .noSpace)
    (h : modelOutM true γk (apply.withHeader (irrTxn tw) hm) L lb (.dispatched o skip)) :
    txnQhOn (GF := GF) γl γk tw γc Q L₀ hm L ⊢ kvRes γc Q (kvStateOf lb (kvLeases γk L)) := by
  have hga := grantedAt_of_dispatched γk _ L lb o skip
    (by rw [dispatchKind_withHeader, irrTxn_kind]; rfl)
    (by first | rfl | simp [apply.withHeader, irrPut, irrTxn, apply.irrEmpty]) hne (Or.inl hns) h
  obtain ⟨st, lt, hst, -, hcap⟩ := h
  -- (#89 step 3 P3, b4) not refused for space, so not capped
  have hnc := fun hc => hns (hcap hc o skip rfl)
  have hlb : kvModel γk L = lb := by unfold kvModel; rw [hst]
  unfold txnQhOn grantedRes
  rw [hlb]
  iintro ⟨(⟨-, H⟩ | ⟨%Hn, -⟩ | %Hn), -⟩
  · iexact H
  · exact absurd hga Hn
  · exact absurd Hn hnc

open Iris.ProofMode in
/-- **A transaction applied with `ErrKeyNotFound`'s error** (kvscw P3, #84; `putKn_of_appliedErrM`'s):
the backend rejected it (the corrupt and capped appliers' errors, the auth package's and the quota's
`ErrNoSpace` are other errors: their message cells), so its taken branch has a flagged put of a key
missing at the log the entry met (the rejection's `txn.checkErrIsAt`, #90 2026-12-08: of every transaction,
leased too; it was the backend step's, of a plain one), whose model at the committed prefix `L` the proposer
learnt (`modelOutM`), with the proposal's result `Q' L`. -/
theorem txnKn_of_appliedErrM (on : Bool) (E : apply.AEnv GF) (ρ : ReqNames) (tw : txn.TxnModelW)
    (hm : apply.HeaderModel) (F : mvcc.Log) (err : GoInterface) (Q' : List EntryModel → IProp GF)
    (kn : GoInterface) (hk : err = kn) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ⊢
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors -∗
      (globalAddr go_etcd_io.etcd.server.v3.etcdserver.errors.ErrKeyNotFound ↦□ kn : IProp GF) -∗
      appliedErrM on E ρ (apply.withHeader (irrTxn tw) hm) F err Q' -∗
      ∃ (L : List EntryModel) (lb : mvcc.Log) (skip : Bool), □ Q' L ∗
        ⌜modelOutM on ρ.kv (apply.withHeader (irrTxn tw) hm) L lb
            (.dispatched (.rejected .backend) skip) ∧
          ¬ txn.PathsIgnOk (mvcc.stateAfter lb)
            (tw.toModel.branch (txn.txnOk (mvcc.stateAfter lb) tw.toModel))⌝ := by
  iintro #Pa #Pe #Hkn H
  subst hk
  ihave #CK := errKeyNotFound_cell $$ Pe
  ihave %Hkn0 : ⌜err ≠ GoInterface.nil⌝ $$ []
  · iunfold EtcdGrove.errVarCell at CK
    icases CK with ⟨%xk, #HK, -⟩
    icombine Hkn HK gives %h
    ipureintro; rw [h]; nofun
  have Hk : apply.dispatchKind (apply.withHeader (irrTxn tw) hm) = .txn := by
    rw [dispatchKind_withHeader, irrTxn_kind]
  iunfold appliedErrM at H
  icases H with ⟨%ar, %v, %L, #Hv, %He, -, Hr, #HQ, -⟩
  iunfold resultIsM at Hr
  icases Hr with ⟨%Hnn, %y, %y', %out, %Hs, %Hao, Hres, -⟩
  obtain ⟨Hstep, -, -, Hmo⟩ := Hs
  replace Hstep := apply.applyStep_of_Cl (apply.not_claimSkips_kind (by rw [Hk]; decide)) Hstep
  rcases out with _ | _ | ⟨o, skip⟩
  · simp only [apply.applyResultIs]
    icases Hres with %h
    exact absurd h Hnn
  · exfalso
    have h1 := Hstep.1
    simp [apply.needAdminPermission, apply.withHeader, irrTxn, apply.irrEmpty] at h1
  simp only [apply.applyResultIs, apply.dispatchResult, _root_.or_true, ↓reduceIte]
  icases Hres with ⟨-, %v', #Hv', Hans, -⟩
  icombine Hv Hv' gives %hvv
  subst hvv
  iunfold apply.dispatchAnswer at Hans
  rw [Hk]
  icases Hans with ⟨%t', %r, %Hop, Hpo⟩
  obtain ⟨Hop', -⟩ := Hop
  simp [apply.withHeader] at Hop'
  subst Hop'
  rw [He]
  rcases o with k | ⟨l, ns⟩
  · simp only [apply.txnAnswerIs, apply.txnOutcomeIs]
    icases Hpo with ⟨-, Hrj⟩
    cases k with
    | corrupt =>
      simp only [apply.rejErrIs]
      iunfold txn.errVarIs at Hrj
      icases Hrj with ⟨%e, #Hc, %Hee⟩
      ihave %h := errorsVar_ne_keyNotFound _ go!"etcdserver: corrupt cluster"
        (by unfold go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs; mem_tac) (by decide) _ _
        $$ Pe Hc Hkn
      exact absurd Hee.symm h
    | noSpace =>
      simp only [apply.rejErrIs]
      iunfold txn.errVarIs at Hrj
      icases Hrj with ⟨%e, #Hc, %Hee⟩
      ihave %h := errorsVar_ne_keyNotFound _ go!"etcdserver: no space"
        (by unfold go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs; mem_tac) (by decide) _ _
        $$ Pe Hc Hkn
      exact absurd Hee.symm h
    | auth =>
      simp only [apply.rejErrIs]
      icases Hrj with ⟨%Hn, #Ha⟩
      iunfold authApplyErrIs at Ha
      icases Ha with ⟨-, #Ha⟩
      ihave %h := authErrVarIs_ne_keyNotFound _ _ Hn $$ Pa Pe Hkn Ha
      exact absurd rfl h
    | notPrimary =>
      exfalso
      have hd := Hstep.2.1
      unfold apply.dispatchStep at hd
      rw [Hk] at hd
      simp only [apply.preV3Kind, apply.storeKind] at hd
      simp at hd
      have hb := chainStep_rejected_notPrimary _ hd
      unfold apply.backendStep at hb
      rw [Hk] at hb
      simp at hb
    | backend =>
      have hd := Hstep.2.1
      unfold apply.dispatchStep at hd
      rw [Hk] at hd
      simp only [apply.preV3Kind, apply.storeKind] at hd
      simp at hd
      have hb := chainStep_rejected_backend _ hd
      unfold apply.backendStep at hb
      rw [Hk] at hb
      obtain ⟨t'', hop, hb⟩ := hb
      simp [apply.withHeader] at hop
      subst hop
      -- (#90) the rejection's key-not-found fact (`checkErrIsAt`), of every transaction
      simp only [apply.rejErrIs]
      iunfold txn.checkErrIsAt at Hrj
      icases Hrj with ⟨-, #Hrk⟩
      ihave %Hnp := Hrk $$ []
      · iunfold EtcdGrove.errVarCell at CK
        icases CK with ⟨%xk, #HK, -⟩
        icombine Hkn HK gives %h
        iunfold txn.errVarIs
        iexists _
        iframe HK
        ipureintro; exact h
      iexists L, y.log, skip
      iframe HQ
      ipureintro
      exact ⟨Hmo, Hnp⟩
  · simp only [apply.txnAnswerIs, apply.txnOutcomeIs, apply.noSpaceErrIs]
    icases Hpo with ⟨⟨-, Hns⟩, -⟩
    cases ns
    · simp only [Bool.false_eq_true, ↓reduceIte]
      icases Hns with %h
      exact absurd h Hkn0
    · simp only [↓reduceIte]
      iunfold txn.errVarIs at Hns
      icases Hns with ⟨%e, #Hc, %Hee⟩
      ihave %h := errorsVar_ne_keyNotFound _ go!"etcdserver: no space"
        (by unfold go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs; mem_tac) (by decide) _ _
        $$ Pe Hc Hkn
      exact absurd Hee.symm h

open Iris.ProofMode in
/-- **A transaction's apply error with what it says of the update** (kvscw P3, #84; `putRefusedRes_intro`'s): from `appliedErrM`
at the proposal's result `Q'`, whose value at a committed prefix where the backend rejected the put
is the client's result `Q` at the token `γc` (`hQ`), with the token and a later credit:
`appliedErr`, and `putRefusedRes` (`ErrKeyNotFound`'s error at lease `0`: the backend's rejection,
`putKn_of_appliedErrM`, so `Q` at a state where the put is refused). -/
theorem txnRefusedRes_intro (on : Bool) (E : apply.AEnv GF) (ρ : ReqNames) (tw : txn.TxnModelW) (hro : txn.txnReadonly tw.toModel = false)
    (hm : apply.HeaderModel) (F : mvcc.Log) (err : GoInterface) (Q' : List EntryModel → IProp GF)
    (γc : GName) (Q : KVState → IProp GF)
    (hQ : ∀ L lb skip, modelOutM on ρ.kv (apply.withHeader (irrTxn tw) hm) L lb
        (.dispatched (.rejected .backend) skip) → ∃ lt, (Q' L ⊢ kvRes γc Q (kvStateOf lb lt))) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ⊢
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors -∗
      appliedErrM on E ρ (apply.withHeader (irrTxn tw) hm) F err Q' -∗ kvResTok γc -∗ £ 1 ={⊤}=∗
      appliedErr E (apply.withHeader (irrTxn tw) hm) F err ∗ txnRefusedRes tw.toModel Q err := by
  iintro #Pa #Pe H Htok Hlc
  ihave #CK := errKeyNotFound_cell $$ Pe
  iunfold EtcdGrove.errVarCell at CK
  icases CK with ⟨%xk, #HK, -⟩
  by_cases hk : err = interface.mkOk
      (go.GoType.PointerType _root_.Perennial.errors.errorString.ty) #xk
  · by_cases hl : txn.txnPlainK tw.toModel ∨ txnPlainL tw.toModel
    · ihave Hp := persistent_entails_left
        (P := iprop(isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ∗
          isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors ∗
          (globalAddr go_etcd_io.etcd.server.v3.etcdserver.errors.ErrKeyNotFound ↦□
            interface.mkOk (go.GoType.PointerType _root_.Perennial.errors.errorString.ty) #xk :
            IProp GF) ∗
          appliedErrM on E ρ (apply.withHeader (irrTxn tw) hm) F err Q'))
        (Q := iprop(∃ (L : List EntryModel) (lb : mvcc.Log) (skip : Bool), □ Q' L ∗
          ⌜modelOutM on ρ.kv (apply.withHeader (irrTxn tw) hm) L lb
              (.dispatched (.rejected .backend) skip) ∧
            ¬ txn.PathsIgnOk (mvcc.stateAfter lb)
              (tw.toModel.branch (txn.txnOk (mvcc.stateAfter lb) tw.toModel))⌝))
        (by
          iintro ⟨#Pa, #Pe, #Hkn, H⟩
          iapply txnKn_of_appliedErrM on E ρ tw hm F err Q' _ hk $$ Pa Pe Hkn H) $$ [H]
      · iframe Pa Pe HK H
      icases Hp with ⟨⟨-, -, -, H⟩, ⟨%L, %lb, %skip, #HQ, %Hφ⟩⟩
      obtain ⟨hmo, hnp⟩ := Hφ
      obtain ⟨lt, hlt⟩ := hQ L lb skip hmo
      ihave #HR := hlt $$ HQ
      imod kvRes_take γc Q _ ⊤ CoPset.subseteq_top $$ HR Htok Hlc with HQ'
      ihave H := appliedErr_of_M _ _ _ _ _ _ (by first | rfl | simp [apply.withHeader, irrPut, irrTxn, apply.irrEmpty]) $$ H
      imodintro
      iframe H
      iunfold txnRefusedRes
      iintro %_ -
      iexists _
      iframe HQ'
      ipureintro
      refine ⟨hro, ?_⟩
      rw [kvStateOf_kvs]; exact hnp
    · ihave H := appliedErr_of_M _ _ _ _ _ _ (by first | rfl | simp [apply.withHeader, irrPut, irrTxn, apply.irrEmpty]) $$ H
      imodintro
      iframe H
      iunfold txnRefusedRes
      iintro %h
      exact absurd h hl
  · ihave H := appliedErr_of_M _ _ _ _ _ _ (by first | rfl | simp [apply.withHeader, irrPut, irrTxn, apply.irrEmpty]) $$ H
    imodintro
    iframe H
    iapply txnRefusedRes_ne tw.toModel Q err _ hk $$ HK

end put

end EtcdGrove
end Perennial
