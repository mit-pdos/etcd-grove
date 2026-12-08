/-
**The read side in the auth mode `on`** (the auth plan's E3r, 2026-10-27; `notes/decisions.md`,
"E3r of the auth plan"). A reader deposits its update with the read index (`kvDep`), and the read
loop fires every deposited update at the state of the committed log (`readCompose`); the read side
is generic in the state function `F` of the deposits (`kvDep`, `regOk`, `readInv`, `isReadNotify`,
... take it, by default the mode `off`'s, `kvStOff`). With auth on the KV invariant's state is the
mode-`on` model's (`kvInv`), so the deposits are at `kvModelSt`.

- `kvModelSt`, `kvStM`: the state function of the mode (`kvStM false` is `kvStOff`);
- `kv_read_compose_on`: the read loop's update from `kvInv` (`kv_read_compose`'s);
- `srvReadFieldsAtM`, `isServerReadM`: the reader's view with the read notifier at the mode's
  state function, the applied index's invariant and the KV invariants of the mode (`srvReadFieldsAt`,
  `isServerRead` at `on = false`, by definition);
- (E3s, 2026-10-27) what a reader with auth on reads: `readWit_fireOn` (`readWit_fire`'s: the
  deposit's result at a committed raft log whose mode-`on` model is the log read, through
  `kv_read_logOn`), `rangeReadOkM` (`rangeReadOk` over the mode's model), and the store's range
  check at a reader's lower bound as the server keeps it (`srvAuthLb`, from the built part's
  `srvUberBase`).

**Additive.** Nothing mode-off changes.

(Strict M1, 2026-11-06: restated as `InvRead`'s read path, over mvcc's API: the reader's view's KV
a store handle, the floors `kvLogLb`, the witness `E.Nx` with the read's receipt and `LogWf'`; the
store's certificates gone, so the KV core's fire and key-length laws take the witness `E.Nx L` alone
(`srvKVInvs` ties it to the model, `kvNxOn`); `srvKVCoreM_cperm`
deleted, mvcc's permit invariant being gone. It imports `ServerOnDefs`, not `ServerOn` and
`AppliedOn`: the read side does not need the built part.)

Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRead
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ServerOnDefs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.KVRead
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.KVReadOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.read.Inv
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ReqOn

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode Iris.Std go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.api.v3

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- **The deposits' state function in the auth mode `on`**: `kvStOff` at `false`, `kvModelSt` from the
server's start state `srvAuthSt0` at `true`. -/
def kvStM (on : Bool) (γk : KVNames) : List EntryModel → KVState :=
  match on with
  | false => kvStOff γk
  | true => kvModelSt γk

theorem kvStM_false (γk : KVNames) : kvStM false γk = kvStOff γk := rfl
theorem kvStM_true (γk : KVNames) : kvStM true γk = kvModelSt γk := rfl

/-- **The server, as a reader sees it, in the auth mode `on`** (`srvReadFieldsAt` with the read
notifier at the mode's state function, `srvAppliedInvM` and `srvKVInvsU`). -/
def srvReadFieldsAtM (on : Bool) (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) (v : ReadFields) :
    IProp GF :=
  iprop(srvReadAddr s ↦□ v.read ∗ isReadNotify v.read γr (kvStM on γr.kv) ∗
    srvKVAddr s ↦□ v.kv ∗ □ mvcc.api.isMvcc v.kv E.γ ∗ ⌜v.kv = E.kv⌝ ∗
    srvLessorAddr s ↦□ v.lessor ∗ apply.isApplyLessor v.lessor E.γ E.Pk E.f E.BkTie E.RO E.RW ∗
    srvAuthStoreAddr s ↦□ v.auth ∗ apply.isAuthStore v.auth E.Pk E.f E.BkTie E.RD E.authMode E.RW ∗
    srvLgAddr s ↦□ v.lg ∗ zapLoggerOk v.lg ∗
    srvCfgFieldAddr s go!"WarningApplyDuration" ↦□ v.wad ∗
    inv srvN (∃ t : w64, sync.atomic.ownUint64 (srvTermAddr s) (DFrac.own 1) t) ∗
    (∃ log₀ : mvcc.Log, srvApi.kvLogLb E.γs log₀ ∗
      ⌜2 ≤ log₀.length ∧ mvcc.LogPutsLe etcdKeyMax log₀⌝) ∗
    srvAppliedInvM s E γr ∗ srvKVInvsU s E γr ∗ srvCommittedInv s γr ∗
    srvApplyWaitAddr s ↦□ v.aw ∗ isWaitTime v.aw (appliedAtLeast γr) ∗
    srvLeaderChangedAddr s ↦□ v.lc ∗ srvFirstCommitAddr s ↦□ v.fc ∗
    srvStoppingAddr s ↦□ v.stopping ∗ stopChan v.stopping ∗
    □ (⌜E.authMode.isOn = true⌝ → isReqAuthBound v.auth E.RD E.authMode) ∗
    -- (srvloops2, 2026-11-21) what the leadership check reads (`ensureLeadership`)
    srvLeadCheckOk s ∗
    -- (lease timing S5 stage B, 2026-12-06) the lease-primary fields (`InvLeasePrimary.lean`)
    srvLeaseClaimInv s E.γcl ∗ srvLeaseConfInv s ∗
    -- (no-mode N3 m5a, 2026-12-06) the view's key: the deployment's auth setting; and the store
    -- runs (every built server is at `.on γa`, never `.any`)
    ⌜γr.kv.au = on ∧ ∃ γa : auth.AuthNames, E.authMode = .on γa⌝)

instance srvReadFieldsAtM_persistent (on : Bool) (s : Loc) (E : apply.AEnv GF) (γr : ReadNames)
    (v : ReadFields) : Persistent (srvReadFieldsAtM on s E γr v) := by
  unfold srvReadFieldsAtM; infer_instance

/-- **The server, as a reader sees it, at the deployment's auth setting `au`** (persistent; no-mode N3
m5a, 2026-12-06: the view's key `γr.kv.au = au`, the server at `.on γa`; until then at the auth mode `on`). -/
def isServerReadM (au : Bool) (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) : IProp GF :=
  iprop(∃ v : ReadFields, srvReadFieldsAtM au s E γr v)

instance isServerReadM_persistent (au : Bool) (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) :
    Persistent (isServerReadM (GF := GF) au s E γr) := by
  unfold isServerReadM; infer_instance

/-- **The lease-primary fields, from the reader's view** (lease timing S5 stage B: `srvReadFieldsAtM`'s
last two conjuncts). -/
theorem isServerReadM_leasePrimary (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) :
    isServerReadM (GF := GF) s E γr ⊢ srvLeaseClaimInv s E.γcl ∗ srvLeaseConfInv s := by
  iintro #H
  iunfold isServerReadM at H
  icases H with ⟨%v, #Hv⟩
  iunfold srvReadFieldsAtM at Hv
  icases Hv with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, #Hc, #Hf, -⟩
  isplitl
  · iexact Hc
  · iexact Hf

theorem isServerReadM_false (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) :
    isServerReadM (GF := GF) s E γr = isServerRead s E γr := rfl

/-- **The store's range check at a reader's lower bound, as the server keeps it** (the auth plan's
E3s, 2026-10-27; persistent): the server's `authStore` field and `authStoreLbM` of it (with auth on,
for any lower bound of the published index: `IsRangePermitted`'s verdict no older than it, the lease
checks' methods at such states, and, auth-guard-completeness 2026-11-14, `IsRangePermitted`'s refusal
with why it refused, `apply.isAuthStoreRangeLbR`). Its only builder, `authStoreKit_on`, supplies all
three. -/
def srvAuthLb (s : Loc) (E : apply.AEnv GF) : IProp GF :=
  iprop(∃ au : GoInterface, srvAuthStoreAddr s ↦□ au ∗ authStoreLbM E.authMode au E.RD)

instance srvAuthLb_persistent (s : Loc) (E : apply.AEnv GF) :
    Persistent (srvAuthLb (GF := GF) s E) := by
  unfold srvAuthLb; infer_instance

/-- **The off proposer's view has the store's range check** (`True` with auth off; the auth-mode
merge's step 5, the mode-off instance of `Range.spec`). -/
theorem srvAuthLb_off (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) :
    isServerReq (GF := GF) s E ρ ⊢ srvAuthLb s E := by
  unfold isServerReq srvReqFieldsAt srvAuthLb
  iintro ⟨⟨%v, -, -, -, -, -, -, -, -, -, -, -, #Ha, -⟩, %h⟩
  have hoff : E.authMode = .off := by
    unfold apply.AEnv.authOn at h
    first | exact E.authOff (by assumption) | exact E.authOff (by simp_all [apply.AEnv.authOn])
  iexists v.auth
  iframe Ha
  rw [hoff]
  unfold authStoreLbM
  ipureintro; trivial

/-- **The server's range check at a bound `n` of the published index** (G2's freeze, 2026-10-30):
the store of the server's `authStore` field (`isAuthStore`'s `permCheck3`, and with auth on
`srvAuthLb`'s check no older than `n`), its passing verdict the class no older than `n`. -/
theorem srvAuthLb_rangeCheck (s : Loc) (E : apply.AEnv GF) (ai : GoInterfaceOk) (n : Nat) :
    srvAuthStoreAddr s ↦□ (GoInterface.ok ai) ∗ srvAuthLb s E ∗ □ auth.authPubLbM E.authMode n ∗
      apply.permCheck3 ai go!"IsRangePermitted" E.RD E.authMode .read ⊢
    □ (∀ (a : Loc) (info : go_etcd_io.etcd.server.v3.auth.AuthInfo) (dq : DFrac) (key re : GoSlice)
      (k e : List w8) (dk de : DFrac),
    {{ a ↦{dq} info ∗ key ↦*{dk} k ∗ re ↦*{de} e ∗ E.RD ∗ ⌜sint.Z key.len < 2 ^ 63 - 1⌝ }}
      (App (App (App (Val #(methods ai.ty go!"IsRangePermitted" ai.v)) (Val #a)) (Val #key))
        (Val #re))
    {{ (err : GoInterface), RET #err; a ↦{dq} info ∗ key ↦*{dk} k ∗ re ↦*{de} e ∗ E.RD ∗
        authApplyErrIs err ∗
        (⌜err = GoInterface.nil⌝ → apply.classResFrom E.authMode n info [(k, e, .read)]) }}) := by
  iintro ⟨#Hf, #HLb, #Hpub, HP3⟩
  cases hM : E.authMode with
  | on γa =>
    iunfold srvAuthLb at HLb
    icases HLb with ⟨%au, #Hf2, #HLbM⟩
    icombine Hf Hf2 gives %Hau
    subst Hau
    rw [hM]
    ihave #HLbR := authStoreLbM_range γa _ E.RD $$ HLbM
    ihave #HR := HLbR $$ Hpub
    iapply apply.rangeCheckFrom_of_isAuthStoreRangeLb $$ HR
  | _ =>
    iapply apply.rangeCheckFrom_of_permCheck3 $$ HP3
    intro γa h; cases h

/-- `srvAuthLb_rangeCheck` with the refusal half (auth-guard-completeness, `isWatchPermitted`): with
auth on, `authStoreLbM`'s row `apply.isAuthStoreRangeLbR`. -/
theorem srvAuthLb_rangeCheckR (s : Loc) (E : apply.AEnv GF) (ai : GoInterfaceOk) (n : Nat) :
    srvAuthStoreAddr s ↦□ (GoInterface.ok ai) ∗ srvAuthLb s E ∗ □ auth.authPubLbM E.authMode n ∗
      apply.permCheck3 ai go!"IsRangePermitted" E.RD E.authMode .read ⊢
    □ (∀ (a : Loc) (info : go_etcd_io.etcd.server.v3.auth.AuthInfo) (dq : DFrac) (key re : GoSlice)
      (k e : List w8) (dk de : DFrac),
    {{ a ↦{dq} info ∗ key ↦*{dk} k ∗ re ↦*{de} e ∗ E.RD ∗ ⌜sint.Z key.len < 2 ^ 63 - 1⌝ }}
      (App (App (App (Val #(methods ai.ty go!"IsRangePermitted" ai.v)) (Val #a)) (Val #key))
        (Val #re))
    {{ (err : GoInterface), RET #err; a ↦{dq} info ∗ key ↦*{dk} k ∗ re ↦*{de} e ∗ E.RD ∗
        authApplyErrIs err ∗
        (⌜err = GoInterface.nil⌝ → apply.classResFrom E.authMode n info [(k, e, .read)]) ∗
        auth.permRefusalM E.authMode n info k e .read err }}) := by
  iintro ⟨#Hf, #HLb, #Hpub, HP3⟩
  cases hM : E.authMode with
  | on γa =>
    iunfold srvAuthLb at HLb
    icases HLb with ⟨%au, #Hf2, #HLbM⟩
    icombine Hf Hf2 gives %Hau
    subst Hau
    rw [hM]
    ihave #HLbR := authStoreLbM_rangeR γa _ E.RD $$ HLbM
    ihave #HR := HLbR $$ Hpub
    iapply apply.rangeCheckFromR_of_isAuthStoreRangeLbR $$ HR
  | _ =>
    iapply apply.rangeCheckFromR_of_permCheck3 $$ HP3
    intro γa h; cases h

/-- **The store's `Revision()` at the reader's lower bound** (auth-guard-completeness G4,
`doSerialize`'s re-check): with auth on, the lease checks' row of `srvAuthLb` (`isAuthStoreLeaseLb`'s
`Revision`, a state no older than `n`); otherwise `True`. -/
theorem srvAuthLb_revision (s : Loc) (E : apply.AEnv GF) (ai : GoInterfaceOk) (n : Nat) :
    srvAuthStoreAddr s ↦□ (GoInterface.ok ai) ∗ srvAuthLb s E ∗ □ auth.authPubLbM E.authMode n ∗
      □ ({{ True }} (App (Val #(methods ai.ty go!"Revision" ai.v)) (Val #()))
        {{ (x : w64), RET #x; auth.revisionVerdict E.authMode x }}) ⊢
    □ ({{ True }} (App (Val #(methods ai.ty go!"Revision" ai.v)) (Val #()))
        {{ (x : w64), RET #x; auth.revisionVerdictFrom E.authMode n x }}) := by
  iintro ⟨#Hf, #HLb, #Hpub, #HRev⟩
  cases hM : E.authMode with
  | on γa =>
    iunfold srvAuthLb at HLb
    icases HLb with ⟨%au, #Hf2, #HLbM⟩
    icombine Hf Hf2 gives %Hau
    subst Hau
    ihave #HL : iprop(□ ∀ n : Nat, auth.authPubLbM (.on γa) n -∗
        isAuthStoreLeaseLb (GoInterface.ok ai) E.RD (.on γa) n) $$ []
    · iapply authStoreLbM_lease γa _ E.RD; rw [← hM]; iexact HLbM
    ihave #Hpub' : auth.authPubLbM (GF := GF) (.on γa) n $$ []
    · rw [← hM]; iexact Hpub
    ihave #HLn := HL $$ Hpub'
    iunfold isAuthStoreLeaseLb at HLn
    icases HLn with ⟨%ai', %Hai', -, #HR, -⟩
    cases Hai'
    iexact HR
  | _ =>
    iintro !> %Φ !> - HΦ
    iapply HRev $$ []
    · itrivial
    iintro !> %x -
    iapply HΦ
    unfold auth.revisionVerdictFrom; itrivial

/-- **A successful `Range` in the auth mode `on`** (`rangeReadOk` with the deposit's committed log
`L` at the mode's model, `kvModel`; `rangeReadOk` at `on = false`, by definition; #81 D12kv, 2026-12-05,
ledger of that date: with the reply's runtime cells, `txn.rangeRespRt`, as `rangeReadOk`). -/
def rangeReadOkM (E : apply.AEnv GF) (γr : ReadNames) (c : w64) (F : mvcc.Log)
    (o : OpFull) (resp : Loc) (Q : List EntryModel → IProp GF) : IProp GF :=
  iprop(∃ log : mvcc.Log, srvApi.kvLogLb E.γs log ∗ E.Nx log ∗ ⧖ (mvcc.logCh log) ∗
    ⌜mvcc.LogWf' log ∧ 2 ≤ log.length ∧ log.length + 3 ≤ 2 ^ 63 ∧ F <+: log⌝ ∗
    (if o.base.serializable then iprop(True) else readLogOk γr c log) ∗
    (if o.base.serializable then iprop(True) else
      ∃ L : List EntryModel, srvRLogLb γr.raft L ∗ ⌜kvModel γr.kv L = log⌝ ∗ □ Q L) ∗
    (∃ crev : Int, txn.rangeResult resp GoInterface.nil log (W64 ((log.length : Int) - 1)) crev o true) ∗
    txn.respHdrOwn (structFieldRef etcdserverpb.RangeResponse go!"Header" resp) ∗ txn.rangeRespRt resp)

theorem rangeReadOkM_false (E : apply.AEnv GF) (γr : ReadNames) (c : w64) (F : mvcc.Log)
    (o : OpFull) (resp : Loc) (Q : List EntryModel → IProp GF) :
    rangeReadOkM (GF := GF) E γr c F o resp Q = rangeReadOk E γr c F o resp Q := rfl

/-- **A failed `Range`'s read facts** (k8s etcd3 7c-2 part 2, S3, 2026-11-06): what `rangeReadOkM`
says of a successful read, at the error: a certified log `log` extending the floor `F`, read after
the read index unless serializable, the deposit's result at a committed raft log whose model is
`log` (the deposit fires at the read index, before the store's read), and the store's compaction
revision `crev` read with it, at most the log's last revision (GAP-1 D2, 2026-11-30: `compactMainRev ≤
curRev` under the read's `s.mu`, from mvcc's reachable states, `txn.reach_crev`), where `P log crev` (the future revision's `rangeFutureAt`, the
compacted one's `rangeCompactedAt`). (R8, 2026-11-08, the second `lean` merge: over mvcc's API, as
`rangeReadOkM`: the log a lower bound of the store's (`kvLogLb`), its raft witness `E.Nx` and
receipt, well formed; the compaction revision's permit `E.Cp crev`, the store invariant's, in place
of `lean`'s `idxCert`/`certOk`/`crevLb`, mvcc's internals.) -/
def rangeErrAt (E : apply.AEnv GF) (γr : ReadNames) (c : w64) (F : mvcc.Log)
    (o : OpFull) (Q : List EntryModel → IProp GF) (P : mvcc.Log → Int → Prop) : IProp GF :=
  iprop(∃ (log : mvcc.Log) (crev : Int), srvApi.kvLogLb E.γs log ∗ □ E.Nx log ∗
    ⧖ (mvcc.logCh log) ∗ □ E.Cp crev ∗
    ⌜mvcc.LogWf' log ∧ 2 ≤ log.length ∧ log.length + 3 ≤ 2 ^ 63 ∧ F <+: log ∧ -1 ≤ crev ∧
      crev ≤ (log.length : Int) - 1 ∧ P log crev⌝ ∗
    (if o.base.serializable then iprop(True) else readLogOk γr c log) ∗
    (if o.base.serializable then iprop(True) else
      ∃ L : List EntryModel, srvRLogLb γr.raft L ∗ ⌜kvModel γr.kv L = log⌝ ∗ □ Q L))

instance rangeErrAt_persistent (E : apply.AEnv GF) (γr : ReadNames) (c : w64)
    (F : mvcc.Log) (o : OpFull) (Q : List EntryModel → IProp GF) (P : mvcc.Log → Int → Prop) :
    Persistent (rangeErrAt E γr c F o Q P) := by
  unfold rangeErrAt; infer_instance

/-- **Which error a failed `Range` returns** (k8s etcd3 7c-2 part 2, S3, 2026-11-06): mvcc's
`ErrFutureRev` or `ErrCompacted`, each with the read's facts at the error (`rangeErrAt`); an auth
package variable (`authErrVarIs`: `doSerialize`'s, S3a); the read index's (`readErrIs`, S3b); or
the read's context error wrapped by `fmt.Errorf`'s `%w`, its description's prefix `rangeKeys`'
(`mvcc.rangeKeysErr`: F1, G2-a). -/
def rangeErrOut (E : apply.AEnv GF) (γr : ReadNames) (c : w64) (F : mvcc.Log)
    (o : OpFull) (Q : List EntryModel → IProp GF) (err : GoInterface) : IProp GF :=
  iprop((∃ ef : GoInterfaceOk,
      (globalAddr go_etcd_io.etcd.server.v3.storage.mvcc.ErrFutureRev ↦□ GoInterface.ok ef : IProp GF) ∗
      ⌜err = GoInterface.ok ef⌝ ∗ rangeErrAt E γr c F o Q (rangeFutureAt o)) ∨
    (∃ ec : GoInterfaceOk,
      (globalAddr go_etcd_io.etcd.server.v3.storage.mvcc.ErrCompacted ↦□ GoInterface.ok ec : IProp GF) ∗
      ⌜err = GoInterface.ok ec⌝ ∗ rangeErrAt E γr c F o Q (rangeCompactedAt o)) ∨
    authErrVarIs err ∨ readErrIs err ∨ mvcc.rangeKeysErr err)

instance rangeErrOut_persistent (E : apply.AEnv GF) (γr : ReadNames) (c : w64)
    (F : mvcc.Log) (o : OpFull) (Q : List EntryModel → IProp GF) (err : GoInterface) :
    Persistent (rangeErrOut E γr c F o Q err) := by
  unfold rangeErrOut; infer_instance

/-- **A message that is neither read error's gRPC description** (k8s etcd3 7c-2 part 2, S5), nor
(kvscw, #84, 2026-12-05) a KV refusal's (`kvRefusalDescs`): what
the `Error()` of each of `Range`'s errors (`rangeErrOut`) returns, so that `togRPCError`'s fallback,
`status.Error(codes.Unknown, err.Error())`, has neither description. -/
def rangeErrMsgOk (m : GoString) : Prop :=
  m ≠ go_etcd_io.etcd.cache.v3.futureRevDesc ∧ m ≠ go_etcd_io.etcd.cache.v3.compactedDesc ∧
    (m ∉ go_etcd_io.etcd.cache.v3.kvRefusalDescs ∧ m ≠ go_etcd_io.etcd.cache.v3.authNotEnabledDesc)

/-- **What a failed `Range`'s gRPC error says** (persistent; k8s etcd3 7c-2 part 2, S4/S5): with the
future revision's gRPC description, `Range`'s error was mvcc's `ErrFutureRev`, with the read's facts
at it (`rangeErrAt`); with the compacted one's, mvcc's `ErrCompacted`, likewise (errdesc stage 2b,
2026-11-21: of a description `m`, `descIs err m`, until then the pure `errDesc err`); never a KV
refusal's (kvscw, #84, 2026-12-05: `kvRefusalDescs`, which `handlerDescs` holds since), nor (#84 part 2
F1) `authNotEnabledDesc`. -/
def rangeErrDesc (E : apply.AEnv GF) (γr : ReadNames) (c : w64) (F : mvcc.Log)
    (o : OpFull) (Q : List EntryModel → IProp GF) (err : GoInterface) : IProp GF :=
  iprop(∃ m : GoString, go_etcd_io.etcd.cache.v3.descIs err m ∗
    (⌜m ≠ go_etcd_io.etcd.cache.v3.futureRevDesc⌝ ∨
      rangeErrAt E γr c F o Q (rangeFutureAt o)) ∗
    (⌜m ≠ go_etcd_io.etcd.cache.v3.compactedDesc⌝ ∨
      rangeErrAt E γr c F o Q (rangeCompactedAt o)) ∗
    ⌜m ∉ go_etcd_io.etcd.cache.v3.kvRefusalDescs ∧ m ≠ go_etcd_io.etcd.cache.v3.authNotEnabledDesc⌝)

instance rangeErrDesc_persistent (E : apply.AEnv GF) (γr : ReadNames) (c : w64)
    (F : mvcc.Log) (o : OpFull) (Q : List EntryModel → IProp GF) (err : GoInterface) :
    Persistent (rangeErrDesc E γr c F o Q err) := by
  unfold rangeErrDesc; infer_instance

/-- **A successful read-only `Txn` in the auth mode `on`** (`txnReadOk` with the deposit's committed
log `L` at the mode's model, `kvModel`; `txnReadOk` at `on = false`, by definition; E3v; #81 D12kv, 2026-12-05,
ledger of that date: with the reply's runtime cells, `txn.txnRespRt`, as `txnReadOk`). -/
def txnReadOkM (E : apply.AEnv GF) (γr : ReadNames) (c : w64) (F : mvcc.Log)
    (t : TxnModel) (Q : List EntryModel → IProp GF) (resp : Loc) : IProp GF :=
  iprop(∃ log : mvcc.Log, srvApi.kvLogLb E.γs log ∗ E.Nx log ∗ ⧖ (mvcc.logCh log) ∗
    ⌜mvcc.LogWf' log ∧ 2 ≤ log.length ∧ log.length + 3 ≤ 2 ^ 63 ∧ F <+: log⌝ ∗
    (if txn.txnSerializable t then iprop(True) else readLogOk γr c log) ∗
    (if txn.txnSerializable t then iprop(True) else
      ∃ L : List EntryModel, srvRLogLb γr.raft L ∗ ⌜kvModel γr.kv L = log⌝ ∗ □ Q L) ∗
    txn.txnResponseIs false (W64 (log.length : Int)) (mvcc.stateAfter log) resp (W64 ((log.length : Int) - 1)) t
      (txn.srvRunTxn (W64 (log.length : Int)) (mvcc.stateAfter log) t).1
      (txn.srvRunTxn (W64 (log.length : Int)) (mvcc.stateAfter log) t).2.2 ∗
    txn.respHdrOwn (structFieldRef etcdserverpb.TxnResponse go!"Header" resp) ∗ txn.txnRespRt resp)

theorem txnReadOkM_false (E : apply.AEnv GF) (γr : ReadNames) (c : w64) (F : mvcc.Log)
    (t : TxnModel) (Q : List EntryModel → IProp GF) (resp : Loc) :
    txnReadOkM (GF := GF) E γr c F t Q resp = txnReadOk E γr c F t Q resp := rfl

end defs

section defsHF
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF] [GoLocalContext]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
attribute [local instance] GooseGlobalGS.gooseInvGS

/-- **A read-only transaction's checks passed no older than `m`** (persistent; E3v): the wire
transaction `tw` whose model `t` is, every permission its checks see (`apply.txnCheckedW`: up to
`authEndOf`, the form the etcd_safe lead's `KV_GetOn_dist` names; `apply.txnCheckedW_of`) granted at
states recorded at indices at least `m` (`apply.verdictsFrom`, E3m's `CheckTxnAuth.specLb`). -/
def txnClassFrom (M : auth.AuthMode) (m : Nat) (info : go_etcd_io.etcd.server.v3.auth.AuthInfo)
    (t : TxnModel) : IProp GF :=
  iprop(∃ (tw : txn.TxnModelW) (L : List apply.Perm3), ⌜tw.toModel = t ∧ apply.txnCheckedW tw L⌝ ∗
    apply.verdictsFrom M m info L)

instance txnClassFrom_persistent (M : auth.AuthMode) (m : Nat)
    (info : go_etcd_io.etcd.server.v3.auth.AuthInfo) (t : TxnModel) :
    Persistent (txnClassFrom (GF := GF) M m info t) := by
  unfold txnClassFrom; infer_instance

end defsHF

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]


/-- Every comparison list has its checked reads (each range end as the model's). -/
theorem cmpsChecked_exists (cs : List CmpModel) : ∃ L, apply.cmpsChecked cs L := by
  induction cs with
  | nil => exact ⟨[], rfl⟩
  | cons cm cs ih =>
    obtain ⟨L, hL⟩ := ih
    exact ⟨(cm.key, cm.rangeEnd, .read) :: L, cm.rangeEnd, L, rfl, hL, rfl⟩

/-- A list of gets has its checked reads. -/
theorem opsChecked_gets (ops : List txn.TxnOpW) (h : ∀ op ∈ ops, apply.opW_isGet op = true) :
    ∃ L, apply.opsChecked ops L := by
  induction ops with
  | nil => exact ⟨[], by simp [apply.opsChecked]⟩
  | cons op ops ih =>
    obtain ⟨L, hL⟩ := ih (fun o ho => h o (List.mem_cons_of_mem _ ho))
    cases op with
    | get o =>
      refine ⟨[(o.key, o.base.rangeEnd, .read)] ++ L, ?_⟩
      simp only [apply.opsChecked]
      exact ⟨_, L, by simp only [apply.opChecked]; exact ⟨_, rfl, rfl⟩, hL, rfl⟩
    | _ => simp [apply.opW_isGet] at h

/-- Off, every check passes (`permVerdictFrom .off` of no error). -/
theorem verdictsFrom_off (m : Nat) (info : go_etcd_io.etcd.server.v3.auth.AuthInfo)
    (L : List apply.Perm3) : ⊢ apply.verdictsFrom (GF := GF) .off m info L := by
  induction L with
  | nil => exact apply.verdictsFrom_nil _ _ _
  | cons x L ih =>
    have h := apply.verdictsFrom_append (GF := GF) .off m info [x] L
    simp only [List.singleton_append] at h
    iapply h
    isplitr
    · unfold apply.verdictsFrom
      iapply BigSepL.bigSepL_singleton.2
      unfold auth.permVerdictFrom; ipureintro; rfl
    · iapply ih

/-- **Off, a read-only transaction's class holds** (`txnClassFrom` at `.off`: every check
passes). -/
theorem txnClassFrom_off (m : Nat) (info : go_etcd_io.etcd.server.v3.auth.AuthInfo)
    (tw : txn.TxnModelW) (h : apply.readonlyW tw) :
    ⊢ txnClassFrom (GF := GF) .off m info tw.toModel := by
  obtain ⟨L1, h1⟩ := cmpsChecked_exists tw.cmps
  obtain ⟨L2, h2⟩ := opsChecked_gets tw.thenOps (fun op ho => h op (List.mem_append_left _ ho))
  obtain ⟨L3, h3⟩ := opsChecked_gets tw.elseOps (fun op ho => h op (List.mem_append_right _ ho))
  unfold txnClassFrom
  iexists tw, L1 ++ (L2 ++ L3)
  isplitr
  · ipureintro; exact ⟨rfl, apply.txnCheckedW_of tw _ ⟨L1, L2, L3, h1, h2, h3, rfl⟩⟩
  iapply verdictsFrom_off

/-- **The auth state at an applied log through an index at least `c` is published** (persistent;
the auth plan's E3u): what a linearizable read waiting for the read index `c` finds in the applied
index's invariant (`appliedPubM`). -/
def appliedPubFrom (E : apply.AEnv GF) (γr : ReadNames) (c : w64) : IProp GF :=
  iprop(∃ i : w64, ⌜uint.Z c ≤ uint.Z i⌝ ∗ appliedPubM E γr i)

instance appliedPubFrom_persistent (E : apply.AEnv GF) (γr : ReadNames) (c : w64) :
    Persistent (appliedPubFrom (GF := GF) E γr c) := by
  unfold appliedPubFrom; infer_instance

end defs

section defsHF
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF] [GoLocalContext]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
attribute [local instance] GooseGlobalGS.gooseInvGS

/-- **A floor of a linearizable read's auth check** (persistent; the auth plan's E3u): in the mode
`on γa`, the model's auth state at a committed raft log through an index at least the read index `c`
is recorded in the store's history at an index at most `m`; so a check whose verdict comes from
states at indices at least `m` (`apply.rangeClassFrom M m`) saw a state no older than the one the
committed log through the read index left. `True` in the other modes. -/
def authFloorAt (M : auth.AuthMode) (γr : ReadNames) (c : w64) (m : Nat) : IProp GF :=
  match M with
  | .on γa => iprop(∃ (A : List EntryModel) (i : Nat), srvRLogLb γr.raft A ∗
      ⌜uint.Z c ≤ uint.Z γr.raft.ai0 + A.length ∧ i ≤ m⌝ ∗
      auth.authStateAt γa i (kvRaftOfOn γr.kv.c0 γr.kv.ch0 (srvAuthSt0, γr.kv.log0, []) A).1)
  | _ => iprop(True)

instance authFloorAt_persistent (M : auth.AuthMode) (γr : ReadNames) (c : w64) (m : Nat) :
    Persistent (authFloorAt (GF := GF) M γr c m) := by
  cases M <;> unfold authFloorAt <;> infer_instance

end defsHF

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]


theorem authFloorAt_off (γr : ReadNames) (c : w64) (m : Nat) :
    authFloorAt (GF := GF) .off γr c m = iprop(True) := rfl

/-- **The server's KV core in the auth mode `on`** (persistent; G2's follow-up, 2026-10-30,
`notes/decisions.md`, "G2's freeze: `srvKVFacts` in either auth mode"): the KV invariant, the
certificates', raft's committed log's, and the store's certificates at the KV's names; at `true` the
mode-`on` invariants from the server's start state `srvAuthSt0`: what a reader of the KV state needs
to fire an update at a certified log (`srvKVCoreM_fire`); a part of `srvKVInvsU` (`srvKVInvsM_core`), without the apply side's
conjuncts (the auth history's tie, the uber-applier contracts). -/
def srvKVCore (E : apply.AEnv GF) (γr : ReadNames) : IProp GF :=
  iprop(kvInv γr.raft γr.kv ∗ kvCertInv γr.raft γr.kv ∗
      srvRaftLogInv γr.raft ∗ □ srvApi.kvStoreInvG E.kv E.γ E.Nx E.Cp E.γs ∗ ⌜envWitOk E⌝ ∗
      ⌜E.Nx = kvNxOn γr.raft γr.kv⌝)

instance srvKVCoreM_persistent (E : apply.AEnv GF) (γr : ReadNames) :
    Persistent (srvKVCore (GF := GF) E γr) := by
  unfold srvKVCore; infer_instance

theorem srvKVCoreM_true (E : apply.AEnv GF) (γr : ReadNames) :
    srvKVCore (GF := GF) E γr =
      iprop(kvInv γr.raft γr.kv ∗ kvCertInv γr.raft γr.kv ∗
        srvRaftLogInv γr.raft ∗ □ srvApi.kvStoreInvG E.kv E.γ E.Nx E.Cp E.γs ∗ ⌜envWitOk E⌝ ∗
        ⌜E.Nx = kvNxOn γr.raft γr.kv⌝) := rfl

/-- `srvKVInvsU`'s KV invariants (`srvKVInvsM_true`'s, in a section without the package's
assumptions). -/
theorem srvKVInvsM_onPart (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) :
    srvKVInvsU (GF := GF) s E γr ⊢ srvKVInvs E γr := by
  unfold srvKVInvsU; iintro ⟨#H, -⟩; iexact H

/-- `srvKVInvsU`'s KV core. -/
theorem srvKVInvsM_core (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) :
    srvKVInvsU (GF := GF) s E γr ⊢ srvKVCore E γr := by
  rw [srvKVCoreM_true]
  iintro #H
  ihave #Hon := srvKVInvsM_onPart s E γr $$ H
  iunfold srvKVInvs at Hon
  icases Hon with ⟨#Hk, #Hc, #Hr, -, #Hs, %Hw, %HNx, -⟩
  isplitl []
  · iexact Hk
  isplitl []
  · iexact Hc
  isplitl []
  · iexact Hr
  isplitl []
  · iexact Hs
  isplitl []
  · ipureintro; exact Hw.1
  ipureintro; exact HNx

/-- The read view's KV core (`srvReadFieldsAtM`'s `srvKVInvsU`, `srvKVInvsM_core`). -/
theorem srvKVCoreM_of_readM (on : Bool) (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) :
    isServerReadM (GF := GF) s E γr ⊢ srvKVCore E γr := by
  iintro #Hsrd
  iunfold isServerReadM at Hsrd
  icases Hsrd with ⟨%v, Hsrd⟩
  iunfold srvReadFieldsAtM at Hsrd
  icases Hsrd with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, #Hkvi, -⟩
  iapply srvKVInvsM_core s E γr $$ Hkvi

/-- The read view's key: the deployment's auth setting is the view's `on`. -/
theorem isServerReadM_au (on : Bool) (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) :
    isServerReadM (GF := GF) s E γr ⊢ ⌜γr.kv.au = on⌝ := by
  iintro #Hsrd
  iunfold isServerReadM at Hsrd
  icases Hsrd with ⟨%v, Hsrd⟩
  iunfold srvReadFieldsAtM at Hsrd
  icases Hsrd with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, %Hau⟩
  ipureintro; exact Hau.1

/-- The read view's store runs: the environment's mode is `.on γa` (no-mode N3 m5a). -/
theorem isServerReadM_authOn (on : Bool) (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) :
    isServerReadM (GF := GF) s E γr ⊢ ⌜∃ γa : auth.AuthNames, E.authMode = .on γa⌝ := by
  iintro #Hsrd
  iunfold isServerReadM at Hsrd
  icases Hsrd with ⟨%v, Hsrd⟩
  iunfold srvReadFieldsAtM at Hsrd
  icases Hsrd with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, %Hau⟩
  ipureintro; exact Hau.2

/-- **At the lease mode `none`, a committed raft log's lease table is empty** (auth-lease
S3a, rev 6: the read side of the guard `on = false ∨ lm = none → lt = []`; `kv_log_plain_on`,
`kvLeasesOn_none`). -/
theorem srvKVCoreM_leases_none (on : Bool) (E : apply.AEnv GF) (γr : ReadNames) (L : List EntryModel) :
    ⊢ srvKVCore E γr -∗ srvRLogLb γr.raft L ={⊤}=∗
      ⌜on = true → γr.kv.lm = .none → kvLeases γr.kv L = []⌝ := by
  rw [srvKVCoreM_true]
  iintro ⟨#HkI, -, #HrI, -⟩ #HL
  imod kv_log_plain_on γr.raft γr.kv L $$ HkI HrI HL with %Hpc
  imodintro; ipureintro
  intro _ hlm
  exact kvLeasesOn_none _ _ (hlm ▸ Hpc.1)

/-- **A read deposit's result row with the guard** (`srvKVCoreM_leases_none` under the row's
serializable branch): what `rangeAnsOkM`/`txnReadAnsM` take from `rangeReadOkM`'s. -/
theorem depQ_leases_none (on b : Bool) (E : apply.AEnv GF) (γr : ReadNames) (log : mvcc.Log)
    (Q : List EntryModel → IProp GF) :
    ⊢ srvKVCore E γr -∗
      (if b then iprop(True) else
        ∃ L : List EntryModel, srvRLogLb γr.raft L ∗ ⌜kvModel γr.kv L = log⌝ ∗ □ Q L) ={⊤}=∗
      (if b then iprop(True) else
        ∃ L : List EntryModel, srvRLogLb γr.raft L ∗ ⌜kvModel γr.kv L = log⌝ ∗
          ⌜on = true → γr.kv.lm = .none → kvLeases γr.kv L = []⌝ ∗ □ Q L) := by
  cases b
  · simp only [Bool.false_eq_true, ite_false]
    iintro #Hc ⟨%L, #HL, %Hm, #HQ⟩
    imod srvKVCoreM_leases_none on E γr L $$ Hc HL with %Hg
    imodintro
    iexists L
    iframe HL HQ
    ipureintro; exact ⟨Hm, Hg⟩
  · simp only [ite_true]
    iintro - - !>; itrivial

/-- **A read update fired at a certified log** (G2's follow-up, 2026-10-30; until then
`client.watch_fire`, auth off only): with the KV core and a log `L` with the store's witness
(`E.Nx L`), the caller's persistent read update of `γ`'s state (the KV invariant's state variable)
fires at the committed state, the state of a log `C` that `L` is a prefix of: `L` is the model of a
committed raft prefix (the witness, tied to the model by the KV core; `srvRLog_lb`). With auth off
(`γr.kv.au = false`, the view's key) the client's half refutes a granting cluster (the share
invariant, `kvSt_client_lg`), so the table is empty. (Strict M1, 2026-11-06: over the witness in
place of mvcc's `certOk` and the sealed logs, whose short case is gone. No-mode N3 m5a, 2026-12-06:
over the one `kvInv`, `on` the deployment's auth setting.) -/
theorem srvKVCoreM_fire (on : Bool)
    (E : apply.AEnv GF) (γr : ReadNames) (γ : KVNames) (hst : γ.st = γr.kv.st) (hau : γr.kv.au = on)
    (L : mvcc.Log) (Q : KVState → IProp GF) :
    ⊢ srvKVCore E γr -∗ E.Nx L -∗
      □ (AU <{ ∃∃ (σ : KVState), etcdKV γ σ }> @ (⊤ \ ↑srvRaftN) \ ↑kvN, ∅
        <{ etcdKV γ σ ∗ ⌜kvRoom σ⌝, COMM □ Q σ }>) ={⊤}=∗
      ∃ (C : mvcc.Log) (lt : LeaseTable), ⌜on = false ∨ γr.kv.lm = .none → lt = []⌝ ∗
        □ Q (kvStateOf C lt) ∗ ⌜L <+: C⌝ := by
  have Hsub : ((⊤ \ ↑srvRaftN) \ ↑kvN : CoPset) ⊆ ⊤ \ ↑kvN := by
    intro p hp
    rw [Iris.Std.LawfulSet.mem_diff, Iris.Std.LawfulSet.mem_diff] at hp
    rw [Iris.Std.LawfulSet.mem_diff]
    exact ⟨CoPset.mem_full, hp.2⟩
  have HkvM := kvMainN_sub
  rw [srvKVCoreM_true]
  iintro #Hinvs Hc #Hau
  icases Hinvs with ⟨#HkI, -, #HrI, -, -, %HNx⟩
  rw [HNx]
  iunfold kvNxOn at Hc
  icases Hc with ⟨%A, #HA, %hA⟩
  obtain ⟨hA, -⟩ := hA
  iunfold kvInv at HkI
  icases HkI with ⟨#HkI, #HkISh0⟩
  iinv HkI with >Hi Hclose
  icases Hi with ⟨%Lf, HLf, Hσ', Hh, %Hok', #Hw, HG⟩
  -- `L` is a prefix of the committed log's model
  imod srvRLog_lb γr.raft (⊤ \ ↑kvMainN) srvRaftN_kvMainN
    Lf A $$ HrI HLf HA with ⟨HLf, %Hp⟩
  ihave %HAi := srvRLogLb_idx γr.raft A $$ HA
  have HpL : L <+: kvModel γr.kv Lf := by
    obtain ⟨A', hA'L, hA'⟩ := srv_eqv_prefix γr.raft A Lf HAi Hp.1 Hp.2.1 Hp.2.2
    rw [← hA, (kvModel_eqv γr.raft γr.kv A A' hA' Hok'.2.2.2.1).1]
    exact kvModel_prefix γr.kv A' Lf hA'L
  cases on
  · -- auth off: the client's half refutes a granting cluster
    ihave #HkISh : □ (⌜γr.kv.lg = true⌝ → kvShareInv γr.kv) $$ []
    · iintro !> %h; iapply HkISh0; ipureintro; exact ⟨h, hau⟩
    imod kvShare_open γr.kv ⊤ (fun _ _ => CoPset.mem_full) $$ HkISh with ⟨Hso, Hsb⟩
    imod (fupd_mask_subseteq Hsub) with Hback
    ihave Hacc := aupd_aacc $$ Hau
    unfold atomic_acc
    imod Hacc with Hacc
    isimp only [texist_cons, texist_nil, Std.Tele.app, ULift.down] at Hacc
    icases Hacc with ⟨%σ, Hc', Hucl⟩
    iunfold etcdKV at Hc'
    ihave Hc2 : ghostVar (GF := GF) γr.kv.st (1 : Qp).half σ $$ [Hc']
    · rw [← hst]; iexact Hc'
    ihave %Hag := ghostVar_agree γr.kv.st _ _ _ _ $$ Hσ' Hc2
    ihave %Hlg := kvSt_client_lg γr.kv _ _ $$ Hso Hσ' Hc2
    icases Hucl with ⟨-, Hcommit⟩
    isimp only [tforall_cons, tforall_nil, Std.Tele.app, ULift.down] at Hcommit
    imod Hcommit $$ [Hc2] with #HQ0
    · iunfold etcdKV; rw [hst]; isplitl [Hc2]
      · iexact Hc2
      · ipureintro; rw [← Hag]; exact kvRoom_modelOn γr.kv Lf Hok'.2.2.2.2.2.2.2.1
    imod Hback with -
    imod Hsb $$ Hso with -
    imod Hclose $$ [HLf Hσ' Hh HG] with -
    · inext; iexists Lf; iframe HLf Hσ' Hh Hw HG; ipureintro; exact Hok'
    imodintro
    iexists kvModel γr.kv Lf, kvLeases γr.kv Lf
    rw [Hag]
    iframe HQ0
    ipureintro
    exact ⟨fun _ => kvLeasesOn_none _ _ (KVNames.lm_of_lg_false Hlg ▸ Hok'.1), HpL⟩
  · -- auth on
    have Hsub' : ((⊤ \ ↑srvRaftN) \ ↑kvN : CoPset) ⊆ ⊤ \ ↑kvMainN :=
      fun p hp => kvN_diff_main ⊤ p (Hsub p hp)
    imod (fupd_mask_subseteq Hsub') with Hback
    ihave Hacc := aupd_aacc $$ Hau
    unfold atomic_acc
    imod Hacc with Hacc
    isimp only [texist_cons, texist_nil, Std.Tele.app, ULift.down] at Hacc
    icases Hacc with ⟨%σ, Hc', Hucl⟩
    iunfold etcdKV at Hc'
    ihave Hc2 : ghostVar (GF := GF) γr.kv.st (1 : Qp).half σ $$ [Hc']
    · rw [← hst]; iexact Hc'
    ihave %Hag := ghostVar_agree γr.kv.st _ _ _ _ $$ Hσ' Hc2
    icases Hucl with ⟨-, Hcommit⟩
    isimp only [tforall_cons, tforall_nil, Std.Tele.app, ULift.down] at Hcommit
    imod Hcommit $$ [Hc2] with #HQ0
    · iunfold etcdKV; rw [hst]; isplitl [Hc2]
      · iexact Hc2
      · ipureintro; rw [← Hag]; exact kvRoom_modelOn γr.kv Lf Hok'.2.2.2.2.2.2.2.1
    imod Hback with -
    imod Hclose $$ [HLf Hσ' Hh HG] with -
    · inext; iexists Lf; iframe HLf Hσ' Hh Hw HG; ipureintro; exact Hok'
    imodintro
    iexists kvModel γr.kv Lf, kvLeases γr.kv Lf
    rw [Hag]
    iframe HQ0
    ipureintro
    refine ⟨fun h => ?_, HpL⟩
    rcases h with h | h
    · cases h
    · exact kvLeasesOn_none _ _ (h ▸ Hok'.1)

/-- **A committed raft prefix's KV model has short keys** (R8, 2026-11-07:
`srvKVCoreM_keys` at a raft prefix `A` in place of the witness, which now carries the key bound:
what the witness's producers prove it with). -/
theorem srvKVCoreM_keysA (E : apply.AEnv GF) (γr : ReadNames) (A : List EntryModel) :
    ⊢ srvKVCore E γr -∗ srvRLogLb γr.raft A ={⊤}=∗
      ⌜mvcc.LogPutsLe etcdKeyMax (kvModel γr.kv A)⌝ := by
  rw [srvKVCoreM_true]
  iintro #Hinvs #HA
  icases Hinvs with ⟨#HkI, -, #HrI, -⟩
  iapply (kvInvOn_keysA γr A) $$ HkI HrI HA

/-- **A log with the store's witness has short keys** (2026-10-30, `notes/keylen.md`): with the KV
core, a log `l` with the witness `E.Nx l` is the model of a committed raft prefix (the KV core's
tie), whose entries the KV invariant keeps short. (Strict M1, 2026-11-06: over the witness in
place of mvcc's sealed logs and `certOk`; the short case, and with it the floor `B`, gone.) -/
theorem srvKVCoreM_keys (E : apply.AEnv GF) (γr : ReadNames) (l : mvcc.Log) :
    ⊢ srvKVCore E γr -∗ E.Nx l ={⊤}=∗ ⌜mvcc.LogPutsLe etcdKeyMax l⌝ := by
  rw [srvKVCoreM_true]
  iintro #Hinvs Hc
  icases Hinvs with ⟨-, -, -, -, -, %HNx⟩
  rw [HNx]
  iunfold kvNxOn at Hc
  icases Hc with ⟨%A, -, %hA⟩
  imodintro; ipureintro; exact hA.2

/-- **A log the server certified has short keys** (2026-10-30, `notes/keylen.md`): what a request
handler holds of the log it read or wrote (the store's witness `E.Nx l`; strict M1: mvcc's
`idxCert` and `certOk` until 2026-11-06), with the server's read view (`srvKVCoreM_keys`). -/
theorem readM_keys (on : Bool) (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) (l : mvcc.Log) :
    ⊢ isServerReadM on s E γr -∗ E.Nx l ={⊤}=∗ ⌜mvcc.LogPutsLe etcdKeyMax l⌝ := by
  iintro #Hsrd Hok
  ihave #Hcore := srvKVCoreM_of_readM on s E γr $$ Hsrd
  iapply (srvKVCoreM_keys E γr l) $$ Hcore Hok

end defs

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- Firing every registered read update at the state of `L`'s mode-`on` model, the KV authority's
half agreeing (`kv_fire_reads`'s). -/
theorem kv_fire_reads_on (γk : KVNames) (L : List EntryModel)
    (hroom : kvRoom (kvModelSt γk L)) :
    ∀ gs : List GName,
      ⊢ ghostVar (GF := GF) γk.st (1 : Qp).half (kvModelSt γk L) -∗
        ([∗list] g ∈ gs, regOk γk g (kvModelSt γk)) -∗
        |={(⊤ \ ↑srvRaftN) \ ↑kvN}=> ghostVar γk.st (1 : Qp).half (kvModelSt γk L) ∗
          readQs gs L
  | [] => by
    iintro Hσ -
    imodintro
    iframe Hσ
    unfold readQs
    iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).2
    itrivial
  | g :: gs => by
    iintro Hσ #Hgs
    icases (BigSepL.bigSepL_cons (Φ := fun _ g => regOk (GF := GF) γk g (kvModelSt γk))).1 $$ Hgs
      with ⟨#Hg, #Hgs'⟩
    iunfold regOk at Hg
    icases Hg with ⟨%Q, #HQ, #Hd⟩
    iunfold kvDep at Hd
    icases Hd with (⟨%Q0, %HQeq, #Hau⟩ | %HQeq)
    rotate_left
    · imod kv_fire_reads_on γk L hroom gs $$ Hσ Hgs' with ⟨Hσ, #Hrest⟩
      imodintro
      iframe Hσ
      unfold readQs
      iapply (BigSepL.bigSepL_cons (Φ := fun _ g => iprop(∃ Q : List EntryModel → IProp GF,
        savedPredOwn (GF := GF) g DFrac.discard Q ∗ □ Q L))).2
      isplitl []
      · iexists Q
        iframe HQ
        rw [HQeq]
        iintro !>; itrivial
      · iexact Hrest
    iunfold kvReadAu at Hau
    iunfold kvAu at Hau
    ihave Hacc := aupd_aacc $$ Hau
    unfold atomic_acc
    imod Hacc with Hacc
    isimp only [texist_cons, texist_nil, Std.Tele.app, ULift.down] at Hacc
    icases Hacc with ⟨%σ, Hc, Hucl⟩
    iunfold etcdKV at Hc
    ihave %Hag := ghostVar_agree γk.st _ _ _ _ $$ Hσ Hc
    icases Hucl with ⟨-, Hcommit⟩
    isimp only [tforall_cons, tforall_nil, Std.Tele.app, ULift.down] at Hcommit
    imod Hcommit $$ [Hc] with #HQ0
    · iunfold etcdKV; isplitl [Hc]
      · iexact Hc
      · ipureintro; rw [← Hag]; exact hroom
    imod kv_fire_reads_on γk L hroom gs $$ Hσ Hgs' with ⟨Hσ, #Hrest⟩
    imodintro
    iframe Hσ
    unfold readQs
    iapply (BigSepL.bigSepL_cons (Φ := fun _ g => iprop(∃ Q : List EntryModel → IProp GF,
      savedPredOwn (GF := GF) g DFrac.discard Q ∗ □ Q L))).2
    isplitl []
    · iexists Q
      iframe HQ
      rw [HQeq]
      iintro !> !>
      rw [Hag]
      iexact HQ0
    · iexact Hrest

/-- The clients' results are ones the server's two logs agree on, in the mode `on`
(`readQs_qinv`'s, through `kvRaftOfOn_eqv`). -/
theorem readQs_qinv_on (γ : ServerRaftNames) (γk : KVNames)
    (gs : List GName) :
    ⊢ kvInv (GF := GF) γ γk -∗ ([∗list] g ∈ gs, regOk γk g (kvModelSt γk)) -∗
      srvQInv γ (readQs gs) := by
  iintro #Hinv #Hgs
  iunfold srvQInv
  iintro !> %A %B %Hab #HA
  iunfold kvInv at Hinv
  icases Hinv with ⟨#Hinv, -⟩
  have HkvM := kvMainN_sub
  iinv Hinv with >Hi Hclose
  icases Hi with ⟨%L, HL, Hσ, Hh, %Hok, #Hw, HG⟩
  imod Hclose $$ [HL Hσ Hh HG] with -
  · inext; iexists L; iframe HL Hσ Hh Hw HG; ipureintro; exact Hok
  ihave HB := readQs_eqv γk (kvModelSt γk) A B
    (by simp only [kvModelSt, (kvModel_eqv γ γk A B Hab Hok.2.2.2.1).1,
      (kvModel_eqv γ γk A B Hab Hok.2.2.2.1).2]) gs $$ Hgs HA
  imodintro
  inext
  iintro !>
  iexact HB

/-- **One read update for the registered clients `gs`, from the KV invariant in the mode `on`**
(`kv_read_compose`'s): at every firing, every client's read update is fired in turn at the state of
the mode-`on` model. -/
theorem kv_read_compose_on (γ : ServerRaftNames) (γk : KVNames)
    (gs : List GName) :
    ⊢ kvInv (GF := GF) γ γk -∗ ([∗list] g ∈ gs, regOk γk g (kvModelSt γk)) -∗
      srvReadAu γ (readQs gs) := by
  have Hdisj := kvN_raftN
  iintro #Hinv #Hgs
  unfold srvReadAu
  isplitr
  rotate_left
  · iapply readQs_qinv_on γ γk gs $$ Hinv Hgs
  iintro !>
  iauintro
  unfold atomic_acc
  iunfold kvInv at Hinv
  icases Hinv with ⟨#Hinv, -⟩
  have HkvM := kvMainN_sub
  iinv Hinv with >Hi Hclose
  icases Hi with ⟨%L, HL, Hσ, Hh, %Hok, #Hw, HG⟩
  rw [show kvStateOf (kvModel γk L) (kvLeases γk L) = kvModelSt γk L from rfl]
  imod (fupd_mask_subseteq (kvN_diff_main (⊤ \ ↑srvRaftN))) with Hb0
  imod kv_fire_reads_on γk L (kvRoom_modelOn γk L Hok.2.2.2.2.2.2.2.1) gs $$ Hσ Hgs with ⟨Hσ, #HQs⟩
  imod Hb0 with -
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
  iapply fupd_mask_intro (Std.LawfulSet.empty_subset)
  iintro Hmask
  iexists L
  iframe HL
  isplit
  · iintro HL
    imod Hmask with -
    imod Hclose $$ [HL Hσ Hh HG] with -
    · inext; iexists L; rw [show kvStateOf (kvModel γk L) (kvLeases γk L) = kvModelSt γk L from rfl]; iframe HL Hσ Hh Hw HG; ipureintro; exact Hok
    imodintro
    itrivial
  · iintro HL
    imod Hmask with -
    imod Hclose $$ [HL Hσ Hh HG] with -
    · inext; iexists L; rw [show kvStateOf (kvModel γk L) (kvLeases γk L) = kvModelSt γk L from rfl]; iframe HL Hσ Hh Hw HG; ipureintro; exact Hok
    imodintro
    iintro !>
    iexact HQs

/-- The clients' results are ones the server's two logs agree on, at the deposits' state function
`kvStOff` (`readQs_qinv`'s over the one `kvInv`, through `kvRaftOfOn_eqv`). -/
theorem readQs_qinv_off (γ : ServerRaftNames) (γk : KVNames) (gs : List GName) :
    ⊢ kvInv (GF := GF) γ γk -∗ ([∗list] g ∈ gs, regOk γk g) -∗ srvQInv γ (readQs gs) := by
  iintro #Hinv #Hgs
  iunfold srvQInv
  iintro !> %A %B %Hab #HA
  iunfold kvInv at Hinv
  icases Hinv with ⟨#Hinv, -⟩
  have HkvM := kvMainN_sub
  iinv Hinv with >Hi Hclose
  icases Hi with ⟨%L, HL, Hσ, Hh, %Hok, #Hw, HG⟩
  imod Hclose $$ [HL Hσ Hh HG] with -
  · inext; iexists L; iframe HL Hσ Hh Hw HG; ipureintro; exact Hok
  ihave HB := readQs_eqv γk (kvStOff γk) A B
    (by simp only [kvStOff, kvModel, kvFold,
      kvRaftOfOn_eqv γ γk.c0 γk.ch0 (srvAuthSt0, γk.log0, []) A B Hab Hok.2.2.2.1]) gs $$ Hgs HA
  imodintro
  inext
  iintro !>
  iexact HB

/-- **One read update for the registered clients `gs`, from the KV invariant with auth off**
(no-mode N3 m5a, 2026-12-06: `kv_read_compose`'s over the one `kvInv`, the deposits at `kvStOff`):
with auth off (`γk.au = false`) the share invariant is there, and a client's half refutes a granting
cluster (`kv_fire_reads`), so the model's state is `kvStOff`'s. -/
theorem kv_read_compose_off (γ : ServerRaftNames) (γk : KVNames) (hau : γk.au = false)
    (gs : List GName) :
    ⊢ kvInv (GF := GF) γ γk -∗ ([∗list] g ∈ gs, regOk γk g) -∗ srvReadAu γ (readQs gs) := by
  have Hdisj := kvN_raftN
  iintro #Hinv #Hgs
  unfold srvReadAu
  isplitr
  rotate_left
  · iapply readQs_qinv_off γ γk gs $$ Hinv Hgs
  iintro !>
  iauintro
  unfold atomic_acc
  iunfold kvInv at Hinv
  icases Hinv with ⟨#Hinv, #HinvSh0⟩
  ihave #HinvSh : □ (⌜γk.lg = true⌝ → kvShareInv γk) $$ []
  · iintro !> %h; iapply HinvSh0; ipureintro; exact ⟨h, hau⟩
  have HkvM := kvMainN_sub
  iinv Hinv with >Hi Hclose
  icases Hi with ⟨%L, HL, Hσ, Hh, %Hok, #Hw, HG⟩
  rw [show kvStateOf (kvModel γk L) (kvLeases γk L) = kvModelSt γk L from rfl]
  imod kvShare_open γk (⊤ \ ↑srvRaftN) Hdisj $$ HinvSh with ⟨Hso, Hsb⟩
  imod kv_fire_reads γk L
    (fun h => by
      show kvStateOf (kvModel γk L) (kvLeases γk L) = kvStateOf (kvModel γk L)
      rw [kvLeasesOn_none γk L (KVNames.lm_of_lg_false h ▸ Hok.1)])
    (kvRoom_modelOn γk L Hok.2.2.2.2.2.2.2.1) gs $$ Hso Hσ Hgs with ⟨Hso, Hσ, #HQs⟩
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
  iapply fupd_mask_intro (Std.LawfulSet.empty_subset)
  iintro Hmask
  iexists L
  iframe HL
  isplit
  · iintro HL
    imod Hmask with -
    imod Hsb $$ Hso with -
    imod Hclose $$ [HL Hσ Hh HG] with -
    · inext; iexists L; rw [show kvStateOf (kvModel γk L) (kvLeases γk L) = kvModelSt γk L from rfl]; iframe HL Hσ Hh Hw HG; ipureintro; exact Hok
    imodintro
    itrivial
  · iintro HL
    imod Hmask with -
    imod Hsb $$ Hso with -
    imod Hclose $$ [HL Hσ Hh HG] with -
    · inext; iexists L; rw [show kvStateOf (kvModel γk L) (kvLeases γk L) = kvModelSt γk L from rfl]; iframe HL Hσ Hh Hw HG; ipureintro; exact Hok
    imodintro
    iintro !>
    iexact HQs

/-- **The reader's view with auth on holds the auth history's tie** (H5; authkv's read half,
2026-10-30): the KV invariants of the mode `on` (`srvKVInvsU`), with the raft log's invariant,
the KV invariant and the tie, what the tie's read law `authStateAt_setup` takes. -/
theorem isServerReadM_tie (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) :
    isServerReadM (GF := GF) s E γr ⊢
      srvRaftLogInv γr.raft ∗ kvInv γr.raft γr.kv ∗ authHistTie E γr := by
  unfold isServerReadM srvReadFieldsAtM
  iintro ⟨%v, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, #Hkvi, -⟩
  ihave #Hkvi := srvKVInvsM_true s E γr $$ Hkvi
  iunfold srvKVInvs at Hkvi
  icases Hkvi with ⟨#Hkv, -, #Hrl, #Htie, -⟩
  isplitl []
  · iexact Hrl
  isplitl []
  · iexact Hkv
  · iexact Htie

/-- **The read loop's update with auth on** (`readCompose` at the mode-`on` state function), from
the KV invariants in the mode. -/
theorem readCompose_on (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) :
    srvKVInvsU (GF := GF) s E γr ⊢ readCompose γr (kvStM true γr.kv) := by
  rw [kvStM_true]
  iintro #Hkvi
  ihave #Hkvi := srvKVInvsM_true s E γr $$ Hkvi
  iunfold srvKVInvs at Hkvi
  icases Hkvi with ⟨#HkvI, -⟩
  iunfold readCompose
  iintro !> %gs #Hgs
  iapply kv_read_compose_on γr.raft γr.kv gs $$ HkvI Hgs

/-- The server's range check at a reader's lower bound, from the built part's store fact. -/
theorem srvAuthLb_of_uberBase (s : Loc) (ua : GoInterface) (E : apply.AEnv GF) :
    srvUberBase (GF := GF) s ua E ⊢ srvAuthLb s E := by
  iintro #Hb
  iunfold srvUberBase at Hb
  icases Hb with ⟨%au, %le, #Hauf, -, -, #HLb, -⟩
  iunfold srvAuthLb
  iexists au
  iframe Hauf HLb

/-- `readIndexOk_log` over the mode's applied index's invariant. -/
theorem readIndexOk_logM (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) (c : w64) :
    ⊢ srvAppliedInvM (GF := GF) s E γr -∗ readIndexOk γr c ={⊤}=∗
      ∃ (ci₀ : w64) (L₀ : mvcc.Log), ⌜uint.Z c ≤ uint.Z ci₀⌝ ∗ appliedLogAt γr ci₀ L₀ ∗
        srvApi.kvLogLb E.γs L₀ ∗ appliedPubM E γr ci₀ := by
  iintro #Hinv #Hok
  iunfold readIndexOk at Hok
  icases Hok with ⟨%ci, %Hci, #Hlb⟩
  iunfold srvAppliedInvM at Hinv
  iinv Hinv with Hi Hclose
  iunfold srvAppliedBodyM at Hi
  icases Hi with ⟨%vat, %v, %L, %M, %p, Hat, >Hauth, >HM, >Hp, >%HMk, >#HL, >#Hc, >#Hkl⟩
  iunfold appliedAtLeast at Hlb
  ihave %Hle := monoNatLbOwn_valid γr.applied _ _ _ $$ Hauth Hlb
  imod Hclose $$ [Hat Hauth HM Hp] with -
  · inext; iunfold srvAppliedBodyM; iexists vat, v, L, M, p; iframe Hat Hauth HM Hp HL Hc Hkl
    ipureintro; exact HMk
  ihave ⟨-, #Hpub⟩ := (kvLogsPubM_iff E γr M v).1 $$ Hkl
  imodintro
  iexists v, L
  iframe HL Hc Hpub
  ipureintro
  have h2 := Hle.2
  word

/-- `readIndexOk_logR` over the mode's applied index's invariant. -/
theorem readIndexOk_logRM (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) (c : w64)
    (log₀ : mvcc.Log) :
    ⊢ srvAppliedInvM (GF := GF) s E γr -∗ readIndexOk γr c -∗ srvApi.kvLogLb E.γs log₀ ={⊤}=∗
      ∃ logR : mvcc.Log, srvApi.kvLogLb E.γs logR ∗ ⌜log₀ <+: logR⌝ ∗ readLogOk γr c logR ∗
        appliedPubFrom E γr c := by
  iintro #Hinv #Hri #Hc0
  imod readIndexOk_logM s E γr c $$ Hinv Hri with ⟨%ci₀, %L₀, %Hci, #HL, #HcL, #Hpub⟩
  ihave #HpF : appliedPubFrom E γr c $$ []
  · iunfold appliedPubFrom; iexists ci₀; iframe Hpub; ipureintro; exact Hci
  ihave #Hc0' := Hc0
  ihave #HcL' := HcL
  iunfold srvApi.kvLogLb at Hc0'
  iunfold srvApi.kvLogLb at HcL'
  ihave %Hpre := mono_list_lb_valid E.γs.slog log₀ L₀ $$ Hc0' HcL'
  imodintro
  rcases Hpre with h | h
  · iexists L₀
    iframe HcL HpF
    isplitr
    · ipureintro; exact h
    iunfold readLogOk
    iframe Hri
    iexists ci₀, L₀
    iframe HL
    ipureintro; exact ⟨Hci, List.prefix_refl _⟩
  · iexists log₀
    iframe Hc0 HpF
    isplitr
    · ipureintro; exact List.prefix_refl _
    iunfold readLogOk
    iframe Hri
    iexists ci₀, L₀
    iframe HL
    ipureintro; exact ⟨Hci, h⟩

/-- **A linearizable read's floor** (E3u): from the reader's bound `n` and the published auth state
at an applied log through the read index (`appliedPubFrom`), a bound `m ≥ n` with the floor at it
(the larger of `n` and the index the published state is recorded at). -/
theorem authFloor_of_pubFrom (E : apply.AEnv GF) (γr : ReadNames) (γa : auth.AuthNames) (c : w64)
    (n : Nat) (hM : E.authMode = .on γa) :
    auth.authPubLbM (GF := GF) (.on γa) n ⊢ appliedPubFrom E γr c -∗
      ∃ m : Nat, ⌜n ≤ m⌝ ∗ auth.authPubLbM (.on γa) m ∗ authFloorAt (.on γa) γr c m := by
  iintro #Hn #HpF
  iunfold appliedPubFrom at HpF
  icases HpF with ⟨%i0, %hci, #Hpi⟩
  iunfold appliedPubM at Hpi
  icases Hpi with ⟨%A, #HA, %hA, #Hpa⟩
  ihave #Hpa' : authPubAt (GF := GF) (.on γa)
      (kvRaftOfOn γr.kv.c0 γr.kv.ch0 (srvAuthSt0, γr.kv.log0, []) A).1 $$ []
  · rw [← hM]; iexact Hpa
  iunfold authPubAt at Hpa'
  icases Hpa' with ⟨%i, #Hlb, #Hst⟩
  have hfl : uint.Z c ≤ uint.Z γr.raft.ai0 + A.length := by omega
  by_cases hni : n ≤ i
  · iexists i
    isplitr
    · ipureintro; exact hni
    isplitr
    · iunfold auth.authPubLbM; iexact Hlb
    iunfold authFloorAt
    iexists A, i
    iframe HA Hst
    ipureintro; exact ⟨hfl, Nat.le_refl _⟩
  · iexists n
    isplitr
    · ipureintro; exact Nat.le_refl _
    iframe Hn
    iunfold authFloorAt
    iexists A, i
    iframe HA Hst
    ipureintro; exact ⟨hfl, by omega⟩

/-- `readServed_logR` over the mode's applied index's invariant. -/
theorem readServed_logRM (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) (c : w64)
    (g : GName) (Q : List EntryModel → IProp GF) (log₀ : mvcc.Log) :
    ⊢ srvAppliedInvM (GF := GF) s E γr -∗ readServed γr c g -∗ savedPredOwn g DFrac.discard Q -∗
      srvApi.kvLogLb E.γs log₀ ={⊤}=∗
      ∃ logR : mvcc.Log, srvApi.kvLogLb E.γs logR ∗ ⌜log₀ <+: logR⌝ ∗ readLogOk γr c logR ∗
        readWitAt γr Q g logR ∗ appliedPubFrom E γr c := by
  iintro #Hinv #Hsv #HQ #Hc0
  iunfold readServed at Hsv
  icases Hsv with ⟨%ci, %ai, %gs, %k, %Hp, #Hai, #HW⟩
  ihave #Hri : readIndexOk γr ci $$ []
  · iunfold readIndexOk; iexists ai; iframe Hai; ipureintro; exact Hp.2.1
  imod readIndexOk_logRM s E γr ci log₀ $$ Hinv Hri Hc0 with ⟨%logR, #HcR, %HpR, #HrlR, #HpF⟩
  iunfold appliedPubFrom at HpF
  icases HpF with ⟨%i, %hi, #Hpi⟩
  ihave #HpF : appliedPubFrom E γr c $$ []
  · iunfold appliedPubFrom; iexists i; iframe Hpi; ipureintro; omega
  imodintro
  iexists logR
  iframe HcR HpF
  isplitr
  · ipureintro; exact HpR
  iunfold readLogOk at HrlR
  icases HrlR with ⟨#Hri', %ci₀, %L₀, %Hc, #HL, %HpL⟩
  isplitr
  · iunfold readLogOk
    isplitr
    · iunfold readIndexOk at Hri'
      icases Hri' with ⟨%c1, %Hc1, #Hl1⟩
      iunfold readIndexOk
      iexists c1; iframe Hl1; ipureintro; omega
    iexists ci₀, L₀
    iframe HL
    ipureintro; exact ⟨by omega, HpL⟩
  iunfold readWitAt
  iexists ci, ci₀, L₀, gs, k
  iframe HL HW HQ
  ipureintro; exact ⟨Hc, Hp.2.2, HpL⟩

/-- **What a linearizable read reads, in the mode `on`** (`kv_read_log`'s): a log `l` with the
mode-`on` witness (`kvNxOn`), extending the log `L₀` applied through `i`, is the mode-`on` model of
a committed raft log through an index at least `i`. (Strict M1, 2026-11-06: over the witness, as
`kv_read_log`.) -/
theorem kv_read_logOn (γr : ReadNames) (E : CoPset) (i : w64) (L₀ l : mvcc.Log) (hp : L₀ <+: l) :
    ⊢ kvLogAtM (GF := GF) γr i L₀ -∗ kvNxOn γr.raft γr.kv l ={E}=∗
      ∃ A, srvRLogLb γr.raft A ∗
        ⌜kvModel γr.kv A = l ∧ uint.Z i ≤ uint.Z γr.raft.ai0 + A.length⌝ := by
  iintro #Hat #Hc
  iunfold kvLogAtM at Hat
  icases Hat with ⟨%AR, #HAR, %HR⟩
  iunfold kvNxOn at Hc
  icases Hc with ⟨%A', #HA', %hA'⟩
  obtain ⟨hA', -⟩ := hA'
  ihave %Hcmp := srvRLogLb_prefix γr.raft AR A' $$ [HAR HA']
  · iframe HAR HA'
  imodintro
  rcases Hcmp with h | h
  · iexists A'
    iframe HA'
    ipureintro
    exact ⟨hA', by have := h.length_le; omega⟩
  · have hk := kvModel_prefix γr.kv A' AR h
    have hk' : l <+: L₀ := by
      have hR2 : L₀ = kvModel γr.kv AR := HR.2
      rw [hA', ← hR2] at hk; exact hk
    have heq : L₀ = l := hp.eq_of_length (Nat.le_antisymm hp.length_le hk'.length_le)
    iexists AR
    iframe HAR
    ipureintro; exact ⟨by rw [← heq]; exact HR.2.symm, by omega⟩

/-- **A served read's result at the log it read, in the mode `on`** (`readWit_fire`'s): `l` is the
mode-`on` model of a committed raft log `L`, and raft's witness gives the client's `□ Q L`.
(Strict M1, 2026-11-06: the witness `E.Nx l`, which `srvKVInvs` ties to `kvNxOn`.) -/
theorem readWit_fireOn (s : Loc) (E : apply.AEnv GF) (γr : ReadNames)
    (Q : List EntryModel → IProp GF) (g : GName) (l : mvcc.Log) :
    ⊢ srvAppliedInvM (GF := GF) s E γr -∗ srvKVInvsU s E γr -∗ readWitAt γr Q g l -∗
      E.Nx l -∗ £ 6
      ={⊤}=∗ ∃ L : List EntryModel, srvRLogLb γr.raft L ∗ ⌜kvModel γr.kv L = l⌝ ∗ □ Q L := by
  iintro #Hainv #Hkvi Hw Hc Hlc
  ihave #Hkvi := srvKVInvsM_true s E γr $$ Hkvi
  iunfold srvKVInvs at Hkvi
  icases Hkvi with ⟨-, -, -, -, -, -, %HNx, -⟩
  rw [HNx]
  ihave #Hc := Hc
  ihave #Hw := Hw
  iunfold readWitAt at Hw
  icases Hw with ⟨%ci, %ci₀, %L₀, %gs, %k, %Hp, #HL, #HW, #HQ⟩
  imod appliedLogAt_kvLogAtM s E γr ci₀ L₀ $$ Hainv HL with #HkL
  imod kv_read_logOn γr ⊤ ci₀ L₀ l Hp.2.2 $$ HkL Hc with ⟨%A, #HA, %HAp⟩
  iunfold srvReadWit at HW
  icases (lc_split (n := 5) (m := 1)).1 $$ Hlc with ⟨Hlc2, Hlc1⟩
  imod HW $$ %A HA %(by omega) Hlc2 with #HQs
  ihave HQL := readQs_get gs A k g Q Hp.2.1 $$ HQs HQ
  imod lc_fupd_elim_later $$ Hlc1 HQL with #HQL
  imodintro
  iexists A
  iframe HA HQL
  ipureintro; exact HAp.1

/-- **The store invariant from the reader's KV invariants** (either auth mode; the `lean` merge,
2026-11-06): what a request path's read of the store (`KV.Rev`, `KV.Range`, `KV.Read`) builds its
update from (`au_read`), with the witness's and permit's facts. -/
theorem srvKVInvsM_kvStoreInv (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) :
    srvKVInvsU (GF := GF) s E γr ⊢
      □ srvApi.kvStoreInvG E.kv E.γ E.Nx E.Cp E.γs ∗ ⌜envWitOk E⌝ := by
  iintro #H
  ihave #H' := srvKVInvsM_true s E γr $$ H
  iunfold srvKVInvs at H'
  icases H' with ⟨-, -, -, -, #Hk, %Hm, -⟩
  iframe Hk
  ipureintro; exact Hm.1

/-- **The server's auth fields, from the proposer's and the reader's views in the auth mode `on`**
(`srvAuthAt_of_views`' at any mode; auth-lease S3c, Draft §7.3: the auth-on lease registrations'
`srvAuthAt`). -/
theorem srvAuthAt_of_viewsM (on : Bool) (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) :
    isServerReqM on s E ρ ∗ isServerReadM on s E γr ⊢ srvAuthAt s E := by
  iintro ⟨#Hq, #Hr⟩
  ihave ⟨%vq, #Hq'⟩ : ∃ v : ReqFields, srvReqFieldsAtM s E ρ v $$ [Hq]
  · iunfold isServerReqM at Hq; icases Hq with ⟨#H, -⟩; iexact H
  iunfold srvReqFieldsAtM at Hq'
  icases Hq' with ⟨-, -, -, -, -, -, -, -, #Hcca, -, -, #Has, #Hreq, -⟩
  iunfold isServerReadM at Hr
  icases Hr with ⟨%vr, Hr⟩
  iunfold srvReadFieldsAtM at Hr
  icases Hr with ⟨-, -, -, -, -, -, -, #Has2, #Hast, -, -, -, -, -, -, -, -, -, -, -, -, -, -, #Hrb, -⟩
  icombine Has Has2 gives %Heq
  ihave #Hreq' : isReqAuth vr.auth E.RD $$ []
  · rw [← Heq]; iexact Hreq
  iunfold srvAuthAt
  iexists vr.auth, vq.cca
  iframe #

end lemmas

end EtcdGrove
end Perennial
