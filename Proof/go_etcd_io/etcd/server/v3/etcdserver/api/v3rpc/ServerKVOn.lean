/-
**The server's contract with auth on** (the auth plan's E3zb, 2026-10-28; `ServerKV.lean`'s, in
the auth mode `on`): the parameters `A : KVAns GF` of `raftKV s A` for the server `s` started with
auth on (`srvKVAnsOn s E ρ γr c F d n tok`). Since the auth component's stage 4 (2026-11-04), the
rows merged over the mode (`srvKVAnsM on`, with `kvOpAuM`, `kvDepOwnM`, `kvDepPreM`; `srvKVAns` and
`srvKVAnsOn` its two rows), and every conjunct of `raftKV` proved once, at `ρ.kv.au`, from the
server's merged linked specs (`EtcdServer.{Put,DeleteRange,Range,Txn}.spec`):
`kvPutOk_of_serverM`, ..., `raftKV_of_serverM`.

**What changes from `srvKVAns`**:
- a call also holds a lower bound `n` of the auth store's published index (`auth.authPubLbM`;
  `0` is free, `authPubLbM_zero`);
- (until N1b-1 a request had also to be of the shape the permission cache decided, `kvReqShape`;
  Go's verdict, `auth.coversX`, is now exact for every request);
- a read's deposit is at the mode-`on` model's state (`rangeDepQOn`, `kvStM true`), and a
  successful read's log is the mode-`on` model's of a committed raft log (`rangeAnsOkOn`,
  `txnReadAnsOn`), with its check's class: the permissions it saw granted at states recorded at an
  index `m ≥ n` (`apply.rangeClassFrom`, `txnClassFrom`), and for a linearizable read no older than
  the auth state the committed log through the read index left (`authFloorAt`);
- a call is at a context carrying the token `tok` (`auth.ctxToken`, gated by the mode; perheap C1a; the parameter is the
  caller's, as the deposit `d` is);
- a successful write's answer is `srvKVAns`'s and the grant (`writeGrantOn`, 2026-10-28): the
  request with the header the server stamped (`hm`) was granted at the committed log `L` before
  its entry (`grantedAt`), the header's user is the empty one or the one `tok` was issued to
  (`hdrBoundT`), and `L` followed by the write's own entry is committed (`pubAfterM`, with the auth
  state after it published). An error answer says nothing more: a refused request's caller needs
  nothing from it (`examples/lib/authwork`'s `Work` panics only when a refused request succeeds).

Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ModeSpecs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.ServerKV
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.RefuseWhy
public import Proof.go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdErrorVar

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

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

/-- A range's result over committed logs under the deposit, at the mode-`on` model's state
(`rangeDepQM` with auth on). -/
abbrev rangeDepQOn (γk : KVNames) : KVDep GF → List EntryModel → IProp GF :=
  rangeDepQM true γk

/-- **What a request must be under the deposit, leases admitted when `lr`** (auth-lease S4 item 5,
Freeze §1.5): `kvDepPre`'s rows, but when `lr` (with auth on at the revocable lease mode, the server's
`putPermitOn`/`txnPermitOn`) a put's lease is free and a writing transaction is plain but for its
puts' leases (`txnPlainL`). (kvscw P5, #84, 2026-12-06) When `kp` (with auth off: `kvDepPreML`'s `on = false`)
a writing transaction's puts may keep the key's lease (`txn.txnPlainK`). -/
def kvDepPreL (kp lr : Prop) (d : KVDep GF) : KVReq → Prop
  | .put o => (∃ Q, d = .op1 (.put o) Q) ∧ (o.leaseID = W64 0 ∨ lr)
  | .range o => kvDepPre d (.range o)
  | .deleteRange o => kvDepPre d (.deleteRange o)
  | .txn cs ts es => ∀ t, txnModelOf cs ts es = some t →
      (txn.txnReadonly t = true ∧ ∀ Q, d = .read Q → txn.txnSerializable t = false) ∨
      ((∃ Q, d = .op1 (.txn t) Q) ∧ (txn.txnPlain t ∨ (kp ∧ txn.txnPlainK t) ∨ (lr ∧ txnPlainL t)) ∧
        ReqOp.siblingSafeL ts ∧ ReqOp.siblingSafeL es ∧ txn.OpsNoCut t.thenOps ∧
        txn.OpsNoCut t.elseOps)

theorem kvDepPreL_mono (kp kp' lr lr' : Prop) (hk : kp → kp') (h : lr → lr') (d : KVDep GF) (q : KVReq)
    (hq : kvDepPreL kp lr d q) : kvDepPreL kp' lr' d q := by
  cases q with
  | put o => exact ⟨hq.1, hq.2.imp id h⟩
  | range o => exact hq
  | deleteRange o => exact hq
  | txn cs ts es =>
    intro t ht
    exact (hq t ht).imp id (fun h' => ⟨h'.1, h'.2.1.imp id (fun h'' => h''.imp
      (fun h3 => ⟨hk h3.1, h3.2⟩) (fun h3 => ⟨h h3.1, h3.2⟩)), h'.2.2⟩)

/-- `kvDepPre` (lease `0`, plain transactions, keep-lease puts admitted) is `kvDepPreL`'s at any `lr`, where
keep-lease puts are (`kp`). -/
theorem kvDepPreL_of_pre (kp lr : Prop) (hkp : kp) (d : KVDep GF) (q : KVReq) (hq : kvDepPre d q) :
    kvDepPreL kp lr d q := by
  cases q with
  | put o => exact ⟨hq.1, Or.inl hq.2⟩
  | range o => exact hq
  | deleteRange o => exact hq
  | txn cs ts es =>
    intro t ht
    exact (hq t ht).imp id (fun h' => ⟨h'.1, Or.inr (Or.inl ⟨hkp, h'.2.1⟩), h'.2.2⟩)

/-- **What a request must be with auth on** (`kvDepPre`'s, leases admitted at the revocable lease
mode `lm`, `kvDepPreL`; N1b-1: no shape of the permission cache's checks). -/
def kvDepPreOn (lm : lease.Mode) (d : KVDep GF) (q : KVReq) : Prop :=
  kvDepPreL False (lm = .revocable) d q

/-- **What a request must be, in the auth mode `on`**: `kvDepPre`, whatever the mode (N1b-1: until
then, with auth on, also the shape the permission cache decided); (kvscw P5, #84, 2026-12-06) a writing
transaction's puts keeping the key's lease only with auth off (`kvDepPreL (on = false) False`). -/
def kvDepPreM (on : Bool) (d : KVDep GF) (q : KVReq) : Prop :=
  kvDepPreL (on = false) False d q

/-- **Where a request's leases are admitted, in the auth mode `on` and the lease mode `lm`** (the
`Serve_dist`-cone change 1 (a), 2026-12-07): a transaction's at the revocable lease mode, in either
auth mode (with auth off the server refutes it, `txnPermit_of_falseI`); a put's with auth on at the
revocable lease mode only. -/
def kvLeaseOkML (on : Bool) (lm : lease.Mode) : KVReq → Prop
  | .txn _ _ _ => lm = .revocable
  | _ => on = true ∧ lm = .revocable

/-- **What a request must be, in the auth mode `on` and the lease mode `lm`** (auth-lease S4 item 5):
`kvDepPreM`'s, leases admitted at the revocable lease mode (`kvDepPreL`): a put's with auth on, a
transaction's in either mode (`kvLeaseOkML`, since the `Serve_dist`-cone change 1 (a), 2026-12-07). -/
def kvDepPreML (on : Bool) (lm : lease.Mode) (wl : Option KVWl) (d : KVDep GF) (q : KVReq) : Prop :=
  kvDepPreL (on = false) (kvLeaseOkML on lm q) d q ∧
    -- (FIT (A) step 2, #81) a put's and a writing transaction's writes within the workload
    kvReqInWO wl q

theorem kvDepPreML_of_M (on : Bool) (lm : lease.Mode) (wl : Option KVWl) (d : KVDep GF) (q : KVReq)
    (h : kvDepPreM on d q) (hw : kvReqInWO wl q) : kvDepPreML on lm wl d q :=
  ⟨kvDepPreL_mono _ _ _ _ id (fun h => h.elim) d q h, hw⟩

theorem kvDepPreML_of_on (lm : lease.Mode) (wl : Option KVWl) (d : KVDep GF) (q : KVReq)
    (h : kvDepPreOn lm d q) (hw : kvReqInWO wl q) : kvDepPreML true lm wl d q :=
  ⟨kvDepPreL_mono _ _ _ _ (fun h => h.elim) (fun h' => by cases q <;> simp [kvLeaseOkML, h']) d q h, hw⟩

/-- **A successful `Range` of `o` with auth on** (`rangeAnsOkM` with auth on). -/
abbrev rangeAnsOkOn (E : apply.AEnv GF) (γr : ReadNames) (c : w64) (F : mvcc.Log) (o : OpFull)
    (resp : Loc) (r : w64) (Q : List EntryModel → IProp GF) : IProp GF :=
  rangeAnsOkM true E γr c F o resp r Q

/-- **A successful read-only `Txn` of `t` with auth on** (`txnReadAnsM` with auth on). -/
abbrev txnReadAnsOn (E : apply.AEnv GF) (γr : ReadNames) (c : w64) (F : mvcc.Log) (t : TxnModel)
    (Q : List EntryModel → IProp GF) (resp : Loc) (r : w64) : IProp GF :=
  txnReadAnsM true E γr c F t Q resp r

/-- An auth info bound to the token (`infoBoundM` with auth on) is `infoBoundT`'s. -/
theorem infoBoundM_tok (s : Loc) (E : apply.AEnv GF) (tok : Option GoString)
    (info : go_etcd_io.etcd.server.v3.auth.AuthInfo) :
    infoBoundM (GF := GF) true s E tok info ⊢ infoBoundT (srvTLSId s) E.authMode tok info := by
  unfold infoBoundM infoBoundT principalBound
  iintro H; iexact H

end defs

section defsHF
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF] [GoLocalContext]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
attribute [local instance] GooseGlobalGS.gooseInvGS

/-- **A read's check, as the answer reports it** (persistent): the permissions the check of `o`
saw granted at states recorded at an index `m` at least the caller's bound `n`, the store
published through `m` (`auth.authPubLbM`; the auth3 A2 read barrier, 2026-11-14), and for a
linearizable read no older than the auth state the committed log through the read index `c` left;
the auth info checked the caller's (`infoBoundT`, E3zb, 2026-10-28). -/
def rangeAuthed (T : IProp GF) (E : apply.AEnv GF) (γr : ReadNames) (c : w64) (n : Nat)
    (tok : Option GoString) (o : OpFull) : IProp GF :=
  iprop(∃ (info : go_etcd_io.etcd.server.v3.auth.AuthInfo) (m : Nat), ⌜n ≤ m⌝ ∗
    apply.rangeClassFrom E.authMode m info o ∗ infoBoundT T E.authMode tok info ∗
    auth.authPubLbM E.authMode m ∗
    (if o.base.serializable then iprop(True) else authFloorAt E.authMode γr c m))

instance rangeAuthed_persistent (T : IProp GF) [Persistent T] (E : apply.AEnv GF) (γr : ReadNames) (c : w64) (n : Nat)
    (tok : Option GoString) (o : OpFull) : Persistent (rangeAuthed (GF := GF) T E γr c n tok o) := by
  unfold rangeAuthed; split <;> infer_instance

/-- **A read-only transaction's checks, as the answer reports them** (`rangeAuthed`'s, the published
bound included: ledger 2026-12-05). -/
def txnAuthed (T : IProp GF) (E : apply.AEnv GF) (γr : ReadNames) (c : w64) (n : Nat)
    (tok : Option GoString) (t : TxnModel) : IProp GF :=
  iprop(∃ (info : go_etcd_io.etcd.server.v3.auth.AuthInfo) (m : Nat), ⌜n ≤ m⌝ ∗
    txnClassFrom E.authMode m info t ∗ infoBoundT T E.authMode tok info ∗ auth.authPubLbM E.authMode m ∗
    (if txn.txnSerializable t then iprop(True) else authFloorAt E.authMode γr c m))

instance txnAuthed_persistent (T : IProp GF) [Persistent T] (E : apply.AEnv GF) (γr : ReadNames) (c : w64) (n : Nat)
    (tok : Option GoString) (t : TxnModel) : Persistent (txnAuthed (GF := GF) T E γr c n tok t) := by
  unfold txnAuthed; split <;> infer_instance

/-- **A header's user is the caller's** (persistent): the empty user, or the one the caller's
token `tok` was issued to (`auth.tokOk`), or the TLS fact `T` (the server's `srvTLSId s`, its TLS
fallback on; a parameter since O2, 2026-11-23) (`principalBound`'s,
over the token instead of the context: `hdrBoundM_tok`). -/
def hdrBoundT (T : IProp GF) (M : auth.AuthMode) (tok : Option GoString) (hm : apply.HeaderModel) :
    IProp GF :=
  iprop(⌜hm.username = (zeroValDef : GoString)⌝ ∨
    ((∃ token : GoString, ⌜tok = some token⌝ ∗ auth.tokOk M token hm.username) ∨ T))

instance hdrBoundT_persistent (T : IProp GF) [Persistent T] (M : auth.AuthMode) (tok : Option GoString)
    (hm : apply.HeaderModel) : Persistent (hdrBoundT (GF := GF) T M tok hm) := by
  unfold hdrBoundT; infer_instance

/-- **A successful write's grant** (persistent; see the file header): for the request `rq0` with
the header the server stamped, granted at the committed log `L` before its entry, the header's user
the caller's, and `L` with the entry committed. -/
def writeGrantOn (T : IProp GF) (E : apply.AEnv GF) (ρ : ReqNames) (tok : Option GoString)
    (rq0 : apply.IRRModel) : IProp GF :=
  iprop(∃ (hm : apply.HeaderModel) (L : List EntryModel),
    ⌜grantedAt ρ.kv (apply.withHeader rq0 hm) L⌝ ∗ hdrBoundT T E.authMode tok hm ∗
    pubAfterM true E ρ (apply.withHeader rq0 hm) L)

instance writeGrantOn_persistent (T : IProp GF) [Persistent T] (E : apply.AEnv GF) (ρ : ReqNames)
    (tok : Option GoString) (rq0 : apply.IRRModel) :
    Persistent (writeGrantOn (GF := GF) T E ρ tok rq0) := by
  unfold writeGrantOn; infer_instance

end defsHF

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]


/-- A header bound to the token (`hdrBoundM` with auth on) is `hdrBoundT`'s. -/
theorem hdrBoundM_tok (s : Loc) (E : apply.AEnv GF) (tok : Option GoString) (hm : apply.HeaderModel) :
    hdrBoundM (GF := GF) true s E tok hm ⊢ hdrBoundT (srvTLSId s) E.authMode tok hm := by
  unfold hdrBoundM hdrBoundT principalBound
  iintro (%h | H)
  · ileft; ipureintro; exact h.1
  · iright; iexact H

end defs

section defsHF
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF] [GoLocalContext]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
attribute [local instance] GooseGlobalGS.gooseInvGS

/-- **A write's grant, as the server tells the client's update** (the auth-mode merge's step 5,
2026-10-29): `writeGrantG` of the write's request (for a transaction, of some wire transaction of
it), the header bound to the caller's token (`hdrBoundT`), past the client's lower bound `L₀` of
the requested log. (Auth-lease S4, Freeze C1) A lease grant's and revocation's likewise (`irrLeaseGrant`,
`irrLeaseRevoke`: the grant `leaseGrantPermitM`/`leaseRevokePermitM` hand the server). -/
def opGrantT (T : IProp GF) (E : apply.AEnv GF) (ρ : ReqNames) (tok : Option GoString) :
    KVOp → List EntryModel → KVState → IProp GF
  | .put o, L₀ => writeGrantG ρ.kv (hdrBoundT T E.authMode tok) (irrPut o) L₀
  | .deleteRange o, L₀ =>
    writeGrantG ρ.kv (hdrBoundT T E.authMode tok) (irrDeleteRange o) L₀
  | .txn t, L₀ => fun σ => iprop(∃ tw : txn.TxnModelW, ⌜tw.toModel = t⌝ ∗
      writeGrantG ρ.kv (hdrBoundT T E.authMode tok) (irrTxn tw) L₀ σ)
  | .leaseGrant id ttl, L₀ =>
    writeGrantG ρ.kv (hdrBoundT T E.authMode tok) (irrLeaseGrant id ttl) L₀
  | .leaseRevoke id, L₀ =>
    writeGrantG ρ.kv (hdrBoundT T E.authMode tok) (irrLeaseRevoke id) L₀
  | _, _ => fun _ => iprop(True)

/-- **A write's grant at a binding `Gb`** (`opGrantT`'s at any binding; #92 7730059901). -/
def opGrantG (γk : KVNames) (Gb : apply.HeaderModel → IProp GF) :
    KVOp → List EntryModel → KVState → IProp GF
  | .put o, L₀ => writeGrantG γk Gb (irrPut o) L₀
  | .deleteRange o, L₀ => writeGrantG γk Gb (irrDeleteRange o) L₀
  | .txn t, L₀ => fun σ => iprop(∃ tw : txn.TxnModelW, ⌜tw.toModel = t⌝ ∗
      writeGrantG γk Gb (irrTxn tw) L₀ σ)
  | .leaseGrant id ttl, L₀ => writeGrantG γk Gb (irrLeaseGrant id ttl) L₀
  | .leaseRevoke id, L₀ => writeGrantG γk Gb (irrLeaseRevoke id) L₀
  | _, _ => fun _ => iprop(True)

theorem opGrantT_eq (T : IProp GF) (E : apply.AEnv GF) (ρ : ReqNames) (tok : Option GoString) (op : KVOp) :
    opGrantT (GF := GF) T E ρ tok op = opGrantG ρ.kv (hdrBoundT T E.authMode tok) op := by
  cases op <;> rfl

/-- **A write's update with auth on, at the token `tok`** (the auth-mode merge's 5a, 2026-10-29):
fired at most once, at a lower bound `L₀` of the requested log the caller holds (`srvReqLogLb`),
told the write's grant (`opGrantG`) when it fires, at a binding `G` the header's binding to the token
(`hdrBoundT`) converts to (`grantConv`, #92 7730059901: an auth-on bridge's view binding; `G := hdrBoundT …`,
`kvOpAuOn_intro`, is today's form). -/
def kvOpAuOn (T : IProp GF) (E : apply.AEnv GF) (ρ : ReqNames) (tok : Option GoString) (op : KVOp)
    (Q : KVState → IProp GF) : IProp GF :=
  iprop(∃ G : apply.HeaderModel → IProp GF, grantConv (hdrBoundT T E.authMode tok) G ∗
    ∃ L₀ : List EntryModel, srvReqLogLb ρ.raft L₀ ∗
    kvAu1G ρ.kv (kvOpStep op) (opGrantG ρ.kv G op L₀) Q)

end defsHF

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]


/-- **The deposit with auth on** (step 5): `kvDepOwn`'s, a write's update told its grant when it
fires (`opGrantT`), at a lower bound `L₀` of the requested log the caller holds
(`srvReqLogLb`). One that ignores the grant is one (`kvDepOwnOn_of_dep`). -/
def kvDepOwnOn (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames)
    (tok : Option GoString) : KVDep GF → IProp GF
  | .op1 o Q => kvOpAuOn (srvTLSId s) E ρ tok o Q
  | d => kvDepOwn ρ γr d

/-- A deposit not told its grant is one (at the empty lower bound). -/
theorem kvDepOwnOn_of_dep (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames)
    (tok : Option GoString) (d : KVDep GF) :
    kvDepOwn (GF := GF) ρ γr d ⊢ |==> kvDepOwnOn s E ρ γr tok d := by
  cases d with
  | op1 o Q =>
    simp only [kvDepOwn, kvDepOwnOn, kvOpAuOn]
    iintro H
    imod srvReqLogLb_nil (GF := GF) ρ.raft with #H0
    imodintro
    iexists (hdrBoundT (srvTLSId s) E.authMode tok)
    isplitr
    · iapply grantConv_refl
    iexists []
    iframe H0
    unfold kvOpAu1
    iapply kvAu1_G $$ H
  | none => simp only [kvDepOwn, kvDepOwnOn]; iintro H; imodintro; iexact H
  | op o Q => simp only [kvDepOwn, kvDepOwnOn]; iintro H; imodintro; iexact H
  | read Q => simp only [kvDepOwn, kvDepOwnOn]; iintro H; imodintro; iexact H

/-- **The server's parameters of `raftKV` with auth on** (see the file header): `srvKVAns`'s, with
the caller's lower bound `n` of the published auth index, and a write's deposit told its grant
(`kvDepOwnOn`). -/
def srvKVAnsOn (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (c : w64)
    (F : mvcc.Log) (d : KVDep GF) (n : Nat) (tok : Option GoString) : KVAns GF where
  call ctx := iprop(srvCall s ρ ctx ∗ srvRdCall s E γr c ∗ kvDepOwnOn s E ρ γr tok d ∗
    srvApi.kvLogLb E.γs F ∗ auth.authPubLbM E.authMode n ∗ □ auth.ctxToken ctx tok)
  pre q := (match q with
    | .txn cs ts es => txnInModel cs ts es
    | _ => True) ∧ kvDepPreOn ρ.kv.lm d q
  ok q resp _h r := iprop(srvRdCall s E γr c ∗ match q with
    | .put o => iprop(putAppliedOk s E ρ.rd F o (opDepQ d) resp r ∗
        writeGrantOn (srvTLSId s) E ρ tok (irrPut o))
    | .deleteRange o => iprop(deleteAppliedOk s E ρ.rd F o (opDepQ d) resp r ∗
        writeGrantOn (srvTLSId s) E ρ tok (irrDeleteRange o))
    | .range o => iprop(idCred ρ.ids 1 ∗ srvLeadTimeReader s ∗
        rangeAnsOkOn E γr c F o resp r (rangeDepQOn γr.kv d) ∗ rangeAuthed (srvTLSId s) E γr c n tok o)
    | .txn cs ts es => iprop(srvLeadTimeReader s ∗ ∃ t, ⌜txnModelOf cs ts es = some t⌝ ∗
        if txn.txnReadonly t then iprop(idCred ρ.ids 1 ∗
          txnReadAnsOn E γr c F t (rangeDepQOn γr.kv d) resp r ∗ txnAuthed (srvTLSId s) E γr c n tok t)
        else iprop(txnAppliedAns E ρ.rd F t (opDepQ d) resp r ∗
          ∃ tw : txn.TxnModelW, ⌜tw.toModel = t⌝ ∗ writeGrantOn (srvTLSId s) E ρ tok (irrTxn tw))))
  err q e := iprop(srvRdCall s E γr c ∗ match q with
    | .put o => putErrOk s E ρ F o e
    | .deleteRange o => deleteErrOk s E ρ F o e
    | .range _ => iprop(idCred ρ.ids 1 ∗ srvLeadTimeReader s)
    | .txn cs ts es => iprop(srvLeadTimeReader s ∗ ∃ t, ⌜txnModelOf cs ts es = some t⌝ ∗
        if txn.txnReadonly t then idCred ρ.ids 1 else txnErrOk E ρ F t e))
  revR := mvcc.api.mvccReaders E.γ 1

end defs

section defsHF
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF] [GoLocalContext]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
attribute [local instance] GooseGlobalGS.gooseInvGS

/-- **A write's update in the auth mode `on`** (`kvOpAuOn`'s, the auth component's stage 4): fired at
most once, at a lower bound `L₀` of the requested log the caller holds, told the write's grant
(`opGrantT`) when it fires with auth on (`⌜on = true⌝ → …`). -/
def kvOpAuM (on : Bool) (T : IProp GF) (E : apply.AEnv GF) (ρ : ReqNames) (tok : Option GoString)
    (op : KVOp) (Q : KVState → IProp GF) : IProp GF :=
  iprop(∃ G : apply.HeaderModel → IProp GF, grantConv (hdrBoundT T E.authMode tok) G ∗
    ∃ L₀ : List EntryModel, srvReqLogLb ρ.raft L₀ ∗
    kvAu1G ρ.kv (kvOpStep op) (fun σ => iprop(⌜on = true⌝ → opGrantG ρ.kv G op L₀ σ)) Q)

end defsHF

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]


/-- **A request's deposit in the auth mode `on`**: a write's update by `kvOpAuM`; the rest as
`kvDepOwn`. Off, it is `kvDepOwn` (`kvDepOwnM_of_dep`, `kvDepOwnM_false`); on, `kvDepOwnOn`
(`kvDepOwnM_true`). -/
def kvDepOwnM (on : Bool) (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames)
    (tok : Option GoString) : KVDep GF → IProp GF
  | .op1 o Q => kvOpAuM on (srvTLSId s) E ρ tok o Q
  | d => kvDepOwn ρ γr d

/-- A deposit not told its grant is one in any mode (at the empty lower bound). -/
theorem kvDepOwnM_of_dep (on : Bool) (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames)
    (tok : Option GoString) (d : KVDep GF) :
    kvDepOwn (GF := GF) ρ γr d ⊢ |==> kvDepOwnM on s E ρ γr tok d := by
  cases d with
  | op1 o Q =>
    simp only [kvDepOwn, kvDepOwnM, kvOpAuM]
    iintro H
    imod srvReqLogLb_nil (GF := GF) ρ.raft with #H0
    imodintro
    iexists (hdrBoundT (srvTLSId s) E.authMode tok)
    isplitr
    · iapply grantConv_refl
    iexists []
    iframe H0
    unfold kvOpAu1
    iapply kvAu1_G $$ H
  | none => simp only [kvDepOwn, kvDepOwnM]; iintro H; imodintro; iexact H
  | op o Q => simp only [kvDepOwn, kvDepOwnM]; iintro H; imodintro; iexact H
  | read Q => simp only [kvDepOwn, kvDepOwnM]; iintro H; imodintro; iexact H

/-- Off, a deposit is `kvDepOwn`'s (the committer supplies the vacuous gate). -/
theorem kvDepOwnM_false (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames)
    (tok : Option GoString) (d : KVDep GF) :
    kvDepOwnM (GF := GF) false s E ρ γr tok d ⊢ kvDepOwn ρ γr d := by
  cases d with
  | op1 o Q =>
    simp only [kvDepOwn, kvDepOwnM, kvOpAuM]
    iintro ⟨%G, -, %L₀, -, Hau⟩
    have hG : kvAu1G (GF := GF) ρ.kv (kvOpStep o)
        (fun σ => iprop(⌜false = true⌝ → opGrantG ρ.kv G o L₀ σ)) Q ⊢
        kvAu1 ρ.kv (kvOpStep o) Q := by
      unfold kvAu1G kvAu1
      exact aupd_post_mono (fun _ _ => sep_mono_right (sep_emp.2.trans (sep_mono_right (by
        iintro - %h; cases h))))
    unfold kvOpAu1
    iapply hG $$ Hau
  | none => simp only [kvDepOwn, kvDepOwnM]; iintro H; iexact H
  | op o Q => simp only [kvDepOwn, kvDepOwnM]; iintro H; iexact H
  | read Q => simp only [kvDepOwn, kvDepOwnM]; iintro H; iexact H

/-- On, a deposit is `kvDepOwnOn`'s. -/
theorem kvDepOwnM_true (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames)
    (tok : Option GoString) (d : KVDep GF) :
    kvDepOwnM (GF := GF) true s E ρ γr tok d ⊣⊢ kvDepOwnOn s E ρ γr tok d := by
  cases d with
  | op1 o Q =>
    simp only [kvDepOwnM, kvDepOwnOn, kvOpAuM, kvOpAuOn]
    constructor
    · iintro ⟨%G, #Hc, %L₀, #HL₀, Hau⟩
      iexists G
      iframe Hc
      iexists L₀
      iframe HL₀
      iapply (kvAu1G_mono ρ.kv _ _ _ Q (fun σ => by iintro H %_; iexact H)) $$ Hau
    · iintro ⟨%G, #Hc, %L₀, #HL₀, Hau⟩
      iexists G
      iframe Hc
      iexists L₀
      iframe HL₀
      iapply (kvAu1G_mono ρ.kv _ _ _ Q (fun σ => by iintro H; iapply H; ipureintro; first | rfl | trivial)) $$ Hau
  | none => simp only [kvDepOwnM, kvDepOwnOn]; exact .rfl
  | op o Q => simp only [kvDepOwnM, kvDepOwnOn]; exact .rfl
  | read Q => simp only [kvDepOwnM, kvDepOwnOn]; exact .rfl

/-- **Where a put's or a writing transaction's error comes from, for `togRPCError`'s pass-through**
(persistent; kvscw P4, #84): `nil`, an `*errorString` (an `errors.New` variable's), a context error
(`context.isCtxErr`), or one of protobuf's marshal errors. Each but the last is a leaf without an
`Is` method, so that `togRPCError` passes it through only as a context error (`passedDesc`). -/
def passSrcIs (e : GoInterface) : IProp GF :=
  iprop(⌜e = GoInterface.nil⌝ ∨
    ⌜∃ x : Loc, e = interface.mkOk (go.GoType.PointerType _root_.Perennial.errors.errorString.ty) #x⌝ ∨
    context.isCtxErr e ∨ ⌜proto.marshalErrIs e⌝)

instance passSrcIs_persistent (e : GoInterface) : Persistent (passSrcIs (GF := GF) e) := by
  unfold passSrcIs; infer_instance

/-- **What a failed `Put`'s gRPC error says** (kvscw P4, #84): a description `m` that is no KV
refusal's, or key-not-found's, with, at no lease, the client's update `Q` fired at a state where the
put is refused (`putRefusedAt`); and (error reasons, 2026-12-22) `W m`, what `m` says of `Put`'s error
(`permDescOf`) or of the request (`putRefusedD`). -/
def putErrDesc (o : OpFull) (Q : KVState → IProp GF) (W : GoString → IProp GF) (err : GoInterface) : IProp GF :=
  iprop(∃ m : GoString, go_etcd_io.etcd.cache.v3.descIs err m ∗
    (⌜m ∉ go_etcd_io.etcd.cache.v3.kvRefusalDescs⌝ ∨
      (⌜m = go_etcd_io.etcd.cache.v3.keyNotFoundDesc⌝ ∗
        (⌜o.leaseID = W64 0⌝ -∗ ∃ σ : KVState, Q σ ∗ ⌜putRefusedAt o σ⌝))) ∗ W m)

/-- What a put's description says, weakened. -/
theorem putErrDesc_mono (o : OpFull) (Q : KVState → IProp GF) (W W' : GoString → IProp GF) (err : GoInterface) :
    iprop(□ (∀ m, W m -∗ W' m)) ∗ putErrDesc o Q W err ⊢ putErrDesc o Q W' err := by
  unfold putErrDesc
  iintro ⟨#HW, %m, Hd, Hr, Hm⟩
  iexists m
  iframe Hd Hr
  iapply HW $$ Hm

/-- **The server's answers to the KV calls, in the auth mode `on`** (`raftKV`'s parameter; the auth
component's stage 4): with auth off, `srvKVAns`'s; with auth on, `srvKVAnsOn`'s. Each mode-specific
row is gated (`⌜on = true⌝ → …`) or reads the model at the mode. The gates are not under `□`:
`KVAns.ok` need not be persistent. `rangeAuthed`/`txnAuthed` are gated, not stated off: their
`infoBoundT s .off` asks for a token the off server does not check. (kvscw P4, #84) A put's or a
writing transaction's error answer that is one of protobuf's marshal errors is no context error
(`passL`: `propErrIs`' marshal disjunct carries `notCtxTree`; every other error of theirs is an
`*errorString` or `context.DeadlineExceeded`'s value, `marshalHint_of_propErrIs`,
`notMarshal_of_appliedErrPut`/`Txn`). (error reasons, 2026-12-22) A failed `Put`'s and a failed `Range`'s
`ErrUserEmpty` or `ErrPermissionDenied` says why (`putWhy`, `rangeRefuseWhy`): a put's at a prefix of the requested
log past `L₁`, a lower bound of it the caller gives in the call (nothing to give for `[]`, the default); a read's at
auth states past its read index `c`'s floor. -/
def srvKVAnsM (on : Bool) (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (wl : Option KVWl)
    (c : w64) (F : mvcc.Log) (d : KVDep GF) (n : Nat) (tok : Option GoString)
    (L₁ : List EntryModel := []) : KVAns GF where
  call ctx := iprop(srvCall s ρ ctx ∗ srvRdCall s E γr c ∗ kvDepOwnM on s E ρ γr tok d ∗
    srvApi.kvLogLb E.γs F ∗ auth.authPubLbM E.authMode n ∗
    □ (⌜on = true⌝ → auth.ctxToken ctx tok) ∗
    -- (FIT (A) step 2, #81) the cluster's workload (auth off: its pin; on: `none`)
    kvWlIsM on ρ.kv wl ∗
    -- (error reasons) the caller's lower bound of the requested log
    (match L₁ with | [] => iprop(True) | _ :: _ => srvReqLogLb ρ.raft L₁))
  pre q := (match q with
    | .txn cs ts es => txnInModel cs ts es
    | _ => True) ∧ kvDepPreML on ρ.kv.lm wl d q
  ok q resp _h r := iprop(srvRdCall s E γr c ∗ match q with
    | .put o => iprop(putAppliedOk s E ρ.rd F o (opDepQ d) resp r ∗
        (⌜on = true⌝ → writeGrantOn (srvTLSId s) E ρ tok (irrPut o)))
    | .deleteRange o => iprop(deleteAppliedOk s E ρ.rd F o (opDepQ d) resp r ∗
        (⌜on = true⌝ → writeGrantOn (srvTLSId s) E ρ tok (irrDeleteRange o)))
    | .range o => iprop(idCred ρ.ids 1 ∗ srvLeadTimeReader s ∗
        rangeAnsOkM on E γr c F o resp r (rangeDepQM on γr.kv d) ∗
        (⌜on = true⌝ → rangeAuthed (srvTLSId s) E γr c n tok o))
    | .txn cs ts es => iprop(srvLeadTimeReader s ∗ ∃ t, ⌜txnModelOf cs ts es = some t⌝ ∗
        if txn.txnReadonly t then iprop(idCred ρ.ids 1 ∗
          txnReadAnsM on E γr c F t (rangeDepQM on γr.kv d) resp r ∗
          (⌜on = true⌝ → txnAuthed (srvTLSId s) E γr c n tok t))
        else iprop(txnAppliedAns E ρ.rd F t (opDepQ d) resp r ∗
          (⌜on = true⌝ → ∃ tw : txn.TxnModelW, ⌜tw.toModel = t⌝ ∗ writeGrantOn (srvTLSId s) E ρ tok (irrTxn tw)))))
  err q e := iprop(srvRdCall s E γr c ∗ match q with
    | .put o => iprop(putErrOk s E ρ F o e ∗ (putRefusedRes o (opDepQ d) e ∨ propErrIs e) ∗
        passSrcIs e ∗ putWhy s E ρ tok o L₁ e)
    | .deleteRange o => deleteErrOk s E ρ F o e
    | .range o => iprop(idCred ρ.ids 1 ∗ srvLeadTimeReader s ∗
        rangeErrOut E γr c F o (rangeDepQM on γr.kv d) e ∗ rangeRefuseWhy s E.authMode γr c n tok o e)
    | .txn cs ts es => iprop(srvLeadTimeReader s ∗ ∃ t, ⌜txnModelOf cs ts es = some t⌝ ∗
        if txn.txnReadonly t then iprop(idCred ρ.ids 1 ∗ txnRoErrIs e)
        else iprop(txnErrOk E ρ F t e ∗ (txnRefusedRes t (opDepQ d) e ∨ propErrIs e) ∗
          passSrcIs e)))
  errP q m := match q with
    | .range _ => rangeMsgOk m
    | .put _ => kvMsgOk m
    | .txn _ _ _ => m ∉ go_etcd_io.etcd.cache.v3.kvRefusalDescs
    | _ => True
  passL q e := match q with
    | .put _ => proto.marshalErrIs e
    | .txn cs ts es => ∃ t, txnModelOf cs ts es = some t ∧ txn.txnReadonly t = false ∧
        proto.marshalErrIs e
    | _ => False
  revR := mvcc.api.mvccReaders E.γ 1

/-- A deposit is a read deposit at the mode's model state (`kvDep`'s form). -/
theorem kvDep_of_depM (on : Bool) (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames)
    (tok : Option GoString) (d : KVDep GF) :
    kvDepOwnM on s E ρ γr tok d ⊢ kvDep γr.kv (rangeDepQM on γr.kv d) (kvStM on γr.kv) := by
  iintro H
  iunfold kvDep
  cases d with
  | none => iright; ipureintro; rfl
  | op o Q => iright; ipureintro; rfl
  | op1 o Q => iright; ipureintro; rfl
  | read Q =>
    ileft
    iexists Q
    simp only [kvDepOwnM, kvDepOwn]
    iframe H
    ipureintro; rfl

/-- A put's permit in the mode `on` (`putPermitM`) from its deposit, at a binding
`Gb` of the header that, with auth on, binds it to the caller's token. -/
theorem putPermitM_of_dep (on : Bool) (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames)
    (tok : Option GoString) (d : KVDep GF) (o : OpFull) (Gb : apply.HeaderModel → IProp GF)
    (hGb : on = true → ∀ hm, Gb hm ⊢ hdrBoundT (srvTLSId s) E.authMode tok hm)
    (wl : Option KVWl) (hd : kvDepPreML on ρ.kv.lm wl d (.put o)) :
    kvDepOwnM on s E ρ γr tok d ⊢ putPermitM on ρ.raft ρ.kv Gb o (opDepQ d) := by
  have hd1 := hd
  simp only [kvDepPreML, kvDepPreL, kvLeaseOkML] at hd1
  obtain ⟨⟨⟨Q, rfl⟩, hl⟩, -⟩ := hd1
  cases on with
  | false =>
    have hl0 : o.leaseID = W64 0 := hl.resolve_right (fun h => by cases h.1)
    iintro H
    simp only [putPermitM]
    iapply putPermit_of_dep ρ γr _ o ⟨⟨Q, rfl⟩, hl0⟩
    iapply kvDepOwnM_false $$ H
  | true =>
    iintro H
    ihave H := (kvDepOwnM_true s E ρ γr tok _).1 $$ H
    simp only [putPermitM]
    simp only [kvDepOwnOn, kvOpAuOn, opDepQ, opGrantG]
    icases H with ⟨%G, #Hc, H⟩
    iexists G
    isplitr
    · iapply grantConv_pre Gb (hdrBoundT (srvTLSId s) E.authMode tok) G (hGb rfl) $$ Hc
    iunfold putPermitOn
    isplitr
    · ipureintro; exact hl.imp id (fun h => h.2)
    iexact H

/-- A delete's permit in the mode `on` (`deletePermitM`) from its deposit, at a binding `Gb` as
`putPermitM_of_dep`'s. -/
theorem deletePermitM_of_dep (on : Bool) (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames)
    (γr : ReadNames) (tok : Option GoString) (d : KVDep GF) (o : OpFull)
    (Gb : apply.HeaderModel → IProp GF)
    (hGb : on = true → ∀ hm, Gb hm ⊢ hdrBoundT (srvTLSId s) E.authMode tok hm)
    (wl : Option KVWl) (hd : kvDepPreML on ρ.kv.lm wl d (.deleteRange o)) :
    kvDepOwnM on s E ρ γr tok d ⊢ deletePermitM on ρ.raft ρ.kv Gb o (opDepQ d) := by
  have hd1 := hd
  simp only [kvDepPreML, kvDepPreL, kvDepPre] at hd1
  obtain ⟨⟨Q, rfl⟩, -⟩ := hd1
  cases on with
  | false =>
    iintro H
    simp only [deletePermitM]
    iapply deletePermit_of_dep ρ γr _ o hd.1
    iapply kvDepOwnM_false $$ H
  | true =>
    iintro H
    ihave H := (kvDepOwnM_true s E ρ γr tok _).1 $$ H
    simp only [deletePermitM]
    simp only [kvDepOwnOn, kvOpAuOn, opDepQ, opGrantG]
    icases H with ⟨%G, #Hc, H⟩
    iexists G
    isplitr
    · iapply grantConv_pre Gb (hdrBoundT (srvTLSId s) E.authMode tok) G (hGb rfl) $$ Hc
    iunfold deletePermitOn
    iexact H

/-- A writing transaction's permit in the mode `on` (`txnPermitM`) from its deposit and its shape, at a
binding `Gb` as `putPermitM_of_dep`'s. -/
theorem txnPermitM_of_dep (on : Bool) (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames)
    (tok : Option GoString) (d : KVDep GF) (t : TxnModel) (Gb : apply.HeaderModel → IProp GF)
    (hGb : on = true → ∀ hm, Gb hm ⊢ hdrBoundT (srvTLSId s) E.authMode tok hm)
    (hd : (∃ Q, d = .op1 (.txn t) Q) ∧ (txn.txnPlain t ∨ (on = false ∧ txn.txnPlainK t) ∨
      (ρ.kv.lm = .revocable ∧ txnPlainL t)))
    (hs : txn.txnShape t ∧ txn.txnKeysNodup t) :
    kvDepOwnM on s E ρ γr tok d ⊢ txnPermitM on ρ.raft ρ.kv Gb t (opDepQ d) := by
  obtain ⟨⟨Q, rfl⟩, hp⟩ := hd
  simp only [kvDepOwnM, kvOpAuM, opDepQ, opGrantG]
  iintro ⟨%G, #Hc, %L₀, #HL₀, Hau⟩
  cases on with
  | false =>
    unfold txnPermitM txnPermitMG
    iexists Gb
    isplitr
    · iapply grantConv_refl
    isplitr
    · ipureintro; exact ⟨hp, hs⟩
    iexists L₀
    iframe HL₀
    iapply (kvAu1G_mono ρ.kv _ _ _ Q (fun σ => by iintro - %h; cases h)) $$ Hau
  | true =>
    unfold txnPermitM txnPermitMG
    iexists G
    isplitr
    · iapply grantConv_pre Gb (hdrBoundT (srvTLSId s) E.authMode tok) G (hGb rfl) $$ Hc
    isplitr
    · ipureintro; exact ⟨hp, hs⟩
    iexists L₀
    iframe HL₀
    iexact Hau

end defs

section proofs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [v3_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

/-- **`raftKV`'s `DeleteRange` conjunct in the server's auth mode, from
`EtcdServer.DeleteRange.spec`**. -/
theorem kvDeleteOk_of_serverM (hDel : EtcdServer.DeleteRange.spec (GF := GF) (hG := hG))
    (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (wl : Option KVWl) (c : w64) (F : mvcc.Log)
    (d : KVDep GF) (n : Nat) (tok : Option GoString)
    (L₁ : List EntryModel := []) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        isServerReqM ρ.kv.au s E ρ ⊢
      kvDeleteOk s (srvKVAnsM ρ.kv.au s E ρ γr wl c F d n tok L₁) := by
  iintro ⟨#Hpkg, #Hsrv⟩
  ihave %hEon := isServerReqM_authOn _ s E ρ $$ Hsrv
  iunfold kvDeleteOk
  iintro %ctx %r %o !> %Φ ⟨Hcall, #Hr, #HrH, %Hok⟩ HΦ
  have hd : kvDepPreML ρ.kv.au ρ.kv.lm wl d (.deleteRange o) := Hok.2.2
  simp only [srvKVAnsM]
  icases Hcall with ⟨Hcall, Hrc, Hdep, #HF, -, #HtokK, #Hpin, -⟩
  iunfold srvCall at Hcall
  icases Hcall with ⟨%ci, %cd, %Hci, #Hctx, #Hlib, #Hspan, #Hst, -, Hcred, Hrd⟩
  subst Hci
  ihave ⟨Hard, Hrc⟩ := srvRdCall_rd s E γr c $$ Hrc
  wp_apply hDel s E ρ wl ci cd tok r o (opDepQ d) F $$ [Hrd Hard Hcred Hdep] as %resp %err ⟨Hrd, Hard, Hres⟩
  · iframe #; iframe Hrd Hard Hcred
    isplitr
    · ipureintro; exact hd.2
    -- the gate is `DeleteRange.spec`'s, as in the put
    iapply deletePermitM_of_dep ρ.kv.au s E ρ γr tok d o _ ?hGb wl hd $$ Hdep
    case hGb => intro h hm; exact hdrBoundM_tok s E _ hm
  ihave Hrc := Hrc $$ Hard
  iapply HΦ
  iunfold kvAnswer
  icases Hres with (⟨%Herr, %hm, %rq', %op', %x, %x', %oc, %skip, %Hst, Hpo, Hhdr, #Hrtc, #Hcert, HMint, #Hwit,
    Hcok, Hrcpt, %Hwf, HQv, #Hhb, #Hgate⟩ | ⟨%Hre, #HaE, Hfail⟩)
  · obtain ⟨Hwire, Hop', Hnz, Hstep, ⟨l, rfl⟩, HFx⟩ := Hst
    have Hrq : rq' = apply.withHeader (irrDeleteRange o) hm := Hwire
    subst Herr
    simp only [apply.deleteOutcomeIs, apply.noSpaceErrIs, Bool.false_eq_true, ↓reduceIte]
    icases Hpo with ⟨#Hresp, -⟩
    ihave #Hresp' := Hresp
    iunfold txn.deleteRangeResponseIs at Hresp'
    icases Hresp' with ⟨%Hrn, %h, %sl, %ps, #Hhf, %Hhn, #Hrev, -⟩
    iunfold apply.appliedHdr at Hhdr
    icases Hhdr with ⟨Hown, %Hlen⟩
    ileft
    isplitr
    · ipureintro; exact ⟨trivial, Hrn⟩
    iexists h, W64 ((mvcc.writeRev x.log (txn.delChanges (mvcc.stateAfter x.log) op') : Nat) : Int)
    ihave ⟨#Hhf2, Hw, Hri⟩ := hdr_of_own _ h _ (mvcc.api.mvccReaders E.γ 1)
      (writeRev_ne_zero _ _ Hlen.1 (by have := Hlen.2; omega)) $$ [$Hown]
    · iframe #; ipureintro; exact Hhn
    iframe Hhf2 Hw Hri
    iframe Hrc
    isplitl; rotate_left
    · iintro %hon
      ihave ⟨%L, %Hga, #HpAf⟩ := Hgate $$ %hon
      iunfold writeGrantOn
      iexists hm, L
      rw [← Hrq]
      iframe HpAf
      isplitr
      · ipureintro; exact Hga
      rw [hon]
      iapply hdrBoundM_tok $$ Hhb
    iunfold deleteAppliedOk
    iframe Hrd
    iunfold deleteApplied
    iexists hm, rq', op', x, x', l, skip
    ihave HQv : iprop(∃ lt, ⌜ρ.kv.lm = .none → lt = []⌝ ∗ opDepQ d (kvStateOf x.log lt)) $$ [HQv]
    · icases HQv with ⟨%ltq, %Hltq, HQv⟩
      iexists ltq; iframe HQv; ipureintro; exact Hltq
    iframe Hrtc Hcert HMint Hwit Hcok Hrcpt HQv
    isplitr
    · ipureintro; exact ⟨Hwire, Hop', Hnz, Hstep, rfl, HFx, Hlen.1, Hlen.2⟩
    simp only [apply.deleteOutcomeIs, apply.noSpaceErrIs, Bool.false_eq_true, ↓reduceIte]
    iframe Hresp
    try (ipureintro; exact Hwf)
  · obtain ⟨rfl, Hne⟩ := Hre
    iright
    isplitr
    · iapply srvErrIs_of_applyErrIs _ Hne $$ HaE
    isplitr
    · iintro !> %hF; exact False.elim hF
    isplitr
    · iapply errMsgUnlisted_of_srvErrIs_of _ _ (fun _ => trivial)
      iapply srvErrIs_of_applyErrIs _ Hne $$ HaE
    simp only
    iframe Hrc
    iunfold deleteErrOk
    iframe Hrd
    iunfold deleteErr
    icases Hfail with (⟨%hm, %rq', %Hw, Herr, -⟩ | Hdep)
    · ileft; iexists hm, rq'; iframe Herr; ipureintro; exact Hw
    · iright; iexact Hdep

/-- A message none of `etcdserver/errors`' variables has. -/
theorem errorsMsgs_ne_of (m : GoString)
    (h : m ∉ go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs.map Prod.snd) :
    ∀ p ∈ go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs, p.2 ≠ m := by
  intro p hp heq
  apply h
  rw [← heq]
  exact List.mem_map_of_mem hp

local macro "mem_tac" : tactic =>
  `(tactic| repeat (first | exact List.Mem.head _ | apply List.Mem.tail))

open Iris.ProofMode in
/-- An `errors.New` variable's error: its `Error()` returns its message. -/
theorem errMsgP_of_newVar (X msg : GoString) (P : GoString → Prop) (hP : P msg) (err : GoInterface) :
    EtcdGrove.errorsNewVar (GF := GF) X msg ⊢ globalAddr X ↦□ err -∗ errMsgP err P := by
  iintro #Hv #He
  iunfold EtcdGrove.errorsNewVar at Hv
  icases Hv with ⟨%x, #Hx, #HE⟩
  icombine He Hx gives %Heq
  subst Heq
  iunfold errMsgP
  iexists ⟨go.GoType.PointerType _root_.Perennial.errors.errorString.ty, #x⟩
  isplitr
  · ipureintro; rfl
  iintro %Φ !> - HΦ
  iapply HE
  inext
  iapply HΦ
  ipureintro; exact hP

open Iris.ProofMode in
/-- An `errors.New` variable with its message cell (`errVarCell`) holds an `errors.New` error
(`*errorString`'s `Error()` returns its `s` field). -/
theorem errorsNewVar_of_errVarCell [_root_.Perennial.errors.Assumptions] (X msg : GoString) :
    EtcdGrove.errVarCell (GF := GF) X msg ⊢ EtcdGrove.errorsNewVar X msg := by
  iintro #H
  iunfold EtcdGrove.errVarCell at H
  icases H with ⟨%x, #Hx, #Hs⟩
  iunfold EtcdGrove.errStrCell at Hs
  iunfold EtcdGrove.errorsNewVar
  iexists x
  iframe Hx
  iintro !> %Φ HΦ
  rw [method_unfold]
  wp_auto
  iexact HΦ

open Iris.ProofMode in
/-- A context's error (`isCtxErr`): its `Error()` returns `"context canceled"` or
`"context deadline exceeded"`. -/
theorem errMsgP_of_isCtxErr (P : GoString → Prop)
    (hP : P go!"context canceled" ∧ P go!"context deadline exceeded") (err : GoInterface) :
    context.isCtxErr (GF := GF) err ⊢ errMsgP err P := by
  iintro #He
  iunfold context.isCtxErr at He
  iunfold errMsgP
  icases He with (⟨-, %x, %hx, #Hs⟩ | ⟨-, %hv⟩)
  · subst hx
    iexists ⟨go.GoType.PointerType _root_.Perennial.errors.errorString.ty, #x⟩
    isplitr
    · ipureintro; rfl
    iintro %Φ !> - HΦ
    rw [method_unfold]
    wp_auto
    iapply HΦ
    ipureintro; exact hP.1
  · subst hv
    iexists ⟨context.deadlineExceededError.ty, #(zero_val context.deadlineExceededError)⟩
    isplitr
    · ipureintro; rfl
    iintro %Φ !> - HΦ
    wp_method_call
    unfold context.deadlineExceededError.Error.impl
    wp_auto
    iapply HΦ
    ipureintro; exact hP.2

theorem rangeErrMsgOk_of_prefix (pre s : GoString)
    (h1 : ¬ pre <+: go_etcd_io.etcd.cache.v3.futureRevDesc)
    (h2 : ¬ pre <+: go_etcd_io.etcd.cache.v3.compactedDesc)
    (h3 : ∀ d ∈ go_etcd_io.etcd.cache.v3.kvRefusalDescs, ¬ pre <+: d)
    (h4 : ¬ pre <+: go_etcd_io.etcd.cache.v3.authNotEnabledDesc) : rangeErrMsgOk (pre ++ s) :=
  ⟨fun h => h1 ⟨s, h⟩, fun h => h2 ⟨s, h⟩, fun h => h3 _ h ⟨s, rfl⟩, fun h => h4 ⟨s, h⟩⟩

theorem rangeMsgOk_of_prefix (pre s : GoString)
    (h1 : ¬ pre <+: go_etcd_io.etcd.cache.v3.futureRevDesc)
    (h2 : ¬ pre <+: go_etcd_io.etcd.cache.v3.compactedDesc)
    (h3 : ∀ d ∈ go_etcd_io.etcd.cache.v3.kvRefusalDescs, ¬ pre <+: d)
    (h4 : ¬ pre <+: go_etcd_io.etcd.cache.v3.authNotEnabledDesc)
    (h5 : ∀ d ∈ authnNeverDescs, ¬ pre <+: d) : rangeMsgOk (pre ++ s) :=
  ⟨rangeErrMsgOk_of_prefix pre s h1 h2 h3 h4, fun h => h5 _ h ⟨s, rfl⟩⟩

open Iris.ProofMode in
/-- **The `Error()` of each of `Range`'s errors** (`rangeErrOut`; k8s etcd3 7c-2 part 2, S5) returns
neither read error's gRPC description, nor a denial's or an empty user's (`rangeMsgOk`): mvcc's two (`mvcc: …`), the auth package's
variables (`auth: …`), the read index's (`context …`, `etcdserver: …`), the `rangeKeys` wrap
(`rangeKeys: …`). -/
theorem errMsgP_of_rangeErrOut (E : apply.AEnv GF) (γr : ReadNames) (c : w64)
    (F : mvcc.Log) (o : OpFull) (Q : List EntryModel → IProp GF) (err : GoInterface)
    (hne : err ≠ GoInterface.nil) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc ⊢
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth -∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors -∗
      rangeErrOut E γr c F o Q err -∗ errMsgP err rangeMsgOk := by
  iintro #Pm #Pa #Pe #H
  ihave #Hm : (go_etcd_io.etcd.server.v3.storage.mvcc.mvccInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Pm
  ihave #Ha : (go_etcd_io.etcd.server.v3.auth.authInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Pa
  ihave #Hei : (go_etcd_io.etcd.server.v3.etcdserver.errors.errorsInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Pe
  icases Hei with ⟨-, #Hev, -⟩
  iunfold rangeErrOut at H
  icases H with (⟨%ef, #Hf, %He, -⟩ | ⟨%ec, #Hc, %He, -⟩ | #Hau | #Hrd | #Hk)
  · subst He
    icases Hm with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, #HNF, -⟩
    iapply errMsgP_of_newVar _ _ _ (by unfold rangeMsgOk rangeErrMsgOk; decide) $$ HNF Hf
  · subst He
    icases Hm with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, #HNC, -⟩
    iapply errMsgP_of_newVar _ _ _ (by unfold rangeMsgOk rangeErrMsgOk; decide) $$ HNC Hc
  · iunfold authErrVarIs at Hau
    icases Hau with (%Hn | ⟨%g, %e, %Hg, #Hge, %He⟩)
    · exact absurd Hn hne
    subst He
    obtain ⟨⟨g', m⟩, hmem, rfl⟩ := List.mem_map.1 (authErrVarNames_sub Hg.1)
    icases Ha with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, #HAC, -⟩
    ihave #Hcell := EtcdGrove.errVarCells_mem hmem $$ HAC
    ihave #Hnv := errorsNewVar_of_errVarCell _ _ $$ Hcell
    have hm1 : rangeMsgOk m := by
      refine ⟨⟨?_, ?_, ?_, ?_⟩, notNever_of _ ?_ ?_⟩
      rotate_left 4
      · intro h
        exact go_etcd_io.etcd.server.v3.auth.authErrMsgs_ne_of _
          (by unfold go_etcd_io.etcd.cache.v3.permissionDeniedDesc; decide) _ hmem h
      · intro h
        exact go_etcd_io.etcd.server.v3.auth.authErrMsgs_ne_of _
          (by unfold go_etcd_io.etcd.cache.v3.userEmptyDesc; decide) _ hmem h
      · intro h
        exact go_etcd_io.etcd.server.v3.auth.authErrMsgs_ne_of _
          (by unfold go_etcd_io.etcd.cache.v3.futureRevDesc; decide) _ hmem h
      · intro h
        exact go_etcd_io.etcd.server.v3.auth.authErrMsgs_ne_of _
          (by unfold go_etcd_io.etcd.cache.v3.compactedDesc; decide) _ hmem h
      · intro h
        simp only [go_etcd_io.etcd.cache.v3.kvRefusalDescs, List.mem_cons, List.not_mem_nil,
          or_false] at h
        rcases h with h | h | h
        · exact go_etcd_io.etcd.server.v3.auth.authErrMsgs_ne_of _
            (by unfold go_etcd_io.etcd.cache.v3.keyNotFoundDesc; decide) _ hmem h
        · exact go_etcd_io.etcd.server.v3.auth.authErrMsgs_ne_of _
            (by unfold go_etcd_io.etcd.cache.v3.dupKeyDesc; decide) _ hmem h
        · exact go_etcd_io.etcd.server.v3.auth.authErrMsgs_ne_of _
            (by unfold go_etcd_io.etcd.cache.v3.tooManyOpsDesc; decide) _ hmem h
      · intro h
        exact go_etcd_io.etcd.server.v3.auth.authErrMsgs_ne_of _
          (by unfold go_etcd_io.etcd.cache.v3.authNotEnabledDesc; decide) _ hmem h
    iapply errMsgP_of_newVar _ _ _ hm1 $$ Hnv Hge
  · iunfold readErrIs at Hrd
    icases Hrd with (%Hn | #Hc | #Hs | #Hl | #Ht)
    · exact absurd Hn hne
    · iapply errMsgP_of_isCtxErr _ (by unfold rangeMsgOk rangeErrMsgOk; decide) $$ Hc
    · ihave #Hnv := EtcdGrove.errorsNewVars_mem
        (X := go_etcd_io.etcd.server.v3.etcdserver.errors.ErrStopped) (m := go!"etcdserver: server stopped")
        (by unfold go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs; mem_tac) $$ Hev
      iapply errMsgP_of_newVar _ _ _ (by unfold rangeMsgOk rangeErrMsgOk; decide) $$ Hnv Hs
    · ihave #Hnv := EtcdGrove.errorsNewVars_mem
        (X := go_etcd_io.etcd.server.v3.etcdserver.errors.ErrLeaderChanged) (m := go!"etcdserver: leader changed")
        (by unfold go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs; mem_tac) $$ Hev
      iapply errMsgP_of_newVar _ _ _ (by unfold rangeMsgOk rangeErrMsgOk; decide) $$ Hnv Hl
    · ihave #Hnv := EtcdGrove.errorsNewVars_mem
        (X := go_etcd_io.etcd.server.v3.etcdserver.errors.ErrTimeout) (m := go!"etcdserver: request timed out")
        (by unfold go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs; mem_tac) $$ Hev
      iapply errMsgP_of_newVar _ _ _ (by unfold rangeMsgOk rangeErrMsgOk; decide) $$ Hnv Ht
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
    exact rangeMsgOk_of_prefix _ _
      (by unfold go_etcd_io.etcd.cache.v3.futureRevDesc; decide)
      (by unfold go_etcd_io.etcd.cache.v3.compactedDesc; decide)
      (by unfold go_etcd_io.etcd.cache.v3.kvRefusalDescs go_etcd_io.etcd.cache.v3.keyNotFoundDesc go_etcd_io.etcd.cache.v3.dupKeyDesc go_etcd_io.etcd.cache.v3.tooManyOpsDesc; decide)
      (by unfold go_etcd_io.etcd.cache.v3.authNotEnabledDesc; decide)
      (by unfold authnNeverDescs; decide)

/-- **A message an `Authenticate` error can go out with** when `togRPCError` does not know it: neither
`ErrAuthNotEnabled`'s gRPC description nor (error reasons, 2026-12-22) a denial's or an empty user's
(`authnNeverDescs`). -/
def authnMsgOk (m : GoString) : Prop :=
  m ≠ go_etcd_io.etcd.cache.v3.authNotEnabledDesc ∧ m ∉ authnNeverDescs

/-- `authnMsgOk`, by its three strings. -/
theorem authnMsgOk_of (m : GoString) (h1 : m ≠ go_etcd_io.etcd.cache.v3.authNotEnabledDesc)
    (h2 : m ≠ go_etcd_io.etcd.cache.v3.permissionDeniedDesc)
    (h3 : m ≠ go_etcd_io.etcd.cache.v3.userEmptyDesc) : authnMsgOk m :=
  ⟨h1, by simp only [authnNeverDescs, List.mem_cons, List.not_mem_nil, or_false]; exact fun h => h.elim h2 h3⟩

/-- No `etcdserver/errors` message is one of the three (#84 part 2 (S2)). -/
theorem errorsMsgs_authnMsgOk :
    ∀ p ∈ go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs, authnMsgOk p.2 := by
  intro p hp
  refine authnMsgOk_of _ (errorsMsgs_ne_of _ ?_ p hp) (errorsMsgs_ne_of _ ?_ p hp) (errorsMsgs_ne_of _ ?_ p hp) <;>
    · simp only [go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs,
        go_etcd_io.etcd.cache.v3.authNotEnabledDesc, go_etcd_io.etcd.cache.v3.permissionDeniedDesc,
        go_etcd_io.etcd.cache.v3.userEmptyDesc, List.map_cons, List.map_nil]
      decide

open Iris.ProofMode in
/-- An `etcdserver/errors` variable's `Error()` is not `ErrAuthNotEnabled`'s gRPC description. -/
theorem errMsgP_notAuthnDesc_var (X : GoString)
    (hX : X ∈ go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs.map Prod.fst) (err : GoInterface) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors ⊢
      globalAddr X ↦□ err -∗ errMsgP err authnMsgOk := by
  obtain ⟨⟨X', msg⟩, hmem, rfl⟩ := List.mem_map.1 hX
  iintro #Pe #HX
  ihave #Hei : (go_etcd_io.etcd.server.v3.etcdserver.errors.errorsInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Pe
  icases Hei with ⟨-, #Hev, -⟩
  ihave #Hnv := EtcdGrove.errorsNewVars_mem hmem $$ Hev
  iapply errMsgP_of_newVar X' msg authnMsgOk (errorsMsgs_authnMsgOk _ hmem) $$ Hnv HX

open Iris.ProofMode in
/-- An `etcdserver/errors` variable's error (`txn.errVarIs`), as `errMsgP_notAuthnDesc_var`. -/
theorem errMsgP_notAuthnDesc_errVarIs (X : GoString)
    (hX : X ∈ go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs.map Prod.fst) (err : GoInterface) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors ⊢
      txn.errVarIs X err -∗ errMsgP err authnMsgOk := by
  iintro #Pe #H
  unfold txn.errVarIs
  icases H with ⟨%e, #HX, %He⟩
  subst He
  iapply errMsgP_notAuthnDesc_var X hX _ $$ Pe HX

open Iris.ProofMode in
/-- An auth error variable's `Error()` (`auth: …`) is not `ErrAuthNotEnabled`'s gRPC description
(`etcdserver: …`). -/
theorem errMsgP_notAuthnDesc_authErrVarAnyIs (err : GoInterface) (hne : err ≠ GoInterface.nil) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ⊢
      authErrVarAnyIs err -∗ errMsgP err authnMsgOk := by
  iintro #Pa #Hau
  ihave #Ha : (go_etcd_io.etcd.server.v3.auth.authInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Pa
  iunfold authErrVarAnyIs at Hau
  icases Hau with (%Hn | ⟨%g, %e, %Hg, #Hge, %He⟩)
  · exact absurd Hn hne
  subst He
  obtain ⟨⟨g', m⟩, hmem, rfl⟩ := List.mem_map.1 Hg.1
  icases Ha with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, #HAC, -⟩
  ihave #Hcell := EtcdGrove.errVarCells_mem hmem $$ HAC
  ihave #Hnv := errorsNewVar_of_errVarCell _ _ $$ Hcell
  have hm1 : authnMsgOk m := authnMsgOk_of _
    (go_etcd_io.etcd.server.v3.auth.authErrMsgs_ne_of _
      (by unfold go_etcd_io.etcd.cache.v3.authNotEnabledDesc; decide) _ hmem)
    (go_etcd_io.etcd.server.v3.auth.authErrMsgs_ne_of _
      (by unfold go_etcd_io.etcd.cache.v3.permissionDeniedDesc; decide) _ hmem)
    (go_etcd_io.etcd.server.v3.auth.authErrMsgs_ne_of _
      (by unfold go_etcd_io.etcd.cache.v3.userEmptyDesc; decide) _ hmem)
  iapply errMsgP_of_newVar g' m authnMsgOk hm1 $$ Hnv Hge

open Iris.ProofMode in
theorem errMsgP_notAuthnDesc_authErrVarIs (err : GoInterface) (hne : err ≠ GoInterface.nil) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ⊢
      authErrVarIs err -∗ errMsgP err authnMsgOk := by
  iintro #Pa #Hau
  ihave #Hy := authErrVarAnyIs_of_authErrVarIs err $$ Hau
  iapply errMsgP_notAuthnDesc_authErrVarAnyIs err hne $$ Pa Hy

open Iris.ProofMode in
/-- **The `Error()` of each of `Authenticate`'s errors** (`authnErrIs`; #84 part 2 (S2), 2026-12-06) is
not `ErrAuthNotEnabled`'s gRPC description (`"etcdserver: authentication is not enabled"`), nor (error
reasons, 2026-12-22) `ErrPermissionDenied`'s or `ErrUserEmpty`'s (`authnMsgOk`): the auth
package's start with `auth: `, `etcdserver/errors`' are none of it, the context's are `context …`,
raft's `raft: stopped` and `raft proposal dropped`, the marshal's `proto…` or `string field …`. -/
theorem errMsgP_of_authnErrIs (err : GoInterface) (hne : err ≠ GoInterface.nil) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ⊢
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors -∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3 -∗
      authnErrIs err -∗ errMsgP err authnMsgOk := by
  iintro #Pa #Pe #Pr #H
  have hctx : authnMsgOk go!"context canceled" ∧ authnMsgOk go!"context deadline exceeded" := by
    unfold authnMsgOk; decide
  unfold authnErrIs
  icases H with (#Hrd | ⟨#Hau, -⟩ | ⟨%M, #Hpf⟩)
  · iunfold readErrIs at Hrd
    icases Hrd with (%Hn | #Hc | #Hs | #Hl | #Ht)
    · exact absurd Hn hne
    · iapply errMsgP_of_isCtxErr _ hctx $$ Hc
    · iapply errMsgP_notAuthnDesc_var go_etcd_io.etcd.server.v3.etcdserver.errors.ErrStopped
        (by unfold go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs; simp) _ $$ Pe Hs
    · iapply errMsgP_notAuthnDesc_var go_etcd_io.etcd.server.v3.etcdserver.errors.ErrLeaderChanged
        (by unfold go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs; simp) _ $$ Pe Hl
    · iapply errMsgP_notAuthnDesc_var go_etcd_io.etcd.server.v3.etcdserver.errors.ErrTimeout
        (by unfold go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs; simp) _ $$ Pe Ht
  · iapply errMsgP_notAuthnDesc_authErrVarAnyIs err hne $$ Pa Hau
  · unfold propFailIs
    icases Hpf with (#H1 | ⟨#H2, -⟩ | #H3 | #H4 | #H5 | #H6 | #H7)
    · iapply errMsgP_notAuthnDesc_errVarIs go_etcd_io.etcd.server.v3.etcdserver.errors.ErrTooManyRequests
        (by unfold go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs; simp) _ $$ Pe H1
    · iapply errMsgP_notAuthnDesc_authErrVarIs err hne $$ Pa H2
    · unfold marshalErrIs
      icases H3 with ⟨-, -, -, #Hm⟩
      have hP : ∀ m, proto.marshalErrMsg m → authnMsgOk m := by
        intro m hm
        refine authnMsgOk_of _ ?_ ?_ ?_ <;>
        · intro heq
          subst heq
          unfold proto.marshalErrMsg at hm
          rcases hm with h | h <;> revert h <;> decide
      iapply errMsgP_mono err _ _ hP $$ Hm
    · iapply errMsgP_notAuthnDesc_errVarIs go_etcd_io.etcd.server.v3.etcdserver.errors.ErrRequestTooLarge
        (by unfold go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs; simp) _ $$ Pe H4
    · ihave ⟨#HnS, #HnP, -, -⟩ := raft.errVarMsgs $$ Pr
      unfold raftPropErrIs
      icases H5 with (%Hn | #Hs | #Hd | #Hc)
      · exact absurd Hn hne
      · iapply errMsgP_of_newVar go_etcd_io.raft.v3.ErrStopped go!"raft: stopped" authnMsgOk
          (by unfold authnMsgOk; decide) $$ HnS Hs
      · iapply errMsgP_of_newVar go_etcd_io.raft.v3.ErrProposalDropped go!"raft proposal dropped" authnMsgOk
          (by unfold authnMsgOk; decide) $$ HnP Hd
      · iapply errMsgP_of_isCtxErr _ hctx $$ Hc
    · unfold ctxPropErrIs
      icases H6 with (#Ha | #Hb | #Hc | #Hd)
      · iapply errMsgP_notAuthnDesc_errVarIs go_etcd_io.etcd.server.v3.etcdserver.errors.ErrCanceled
          (by unfold go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs; simp) _ $$ Pe Ha
      · iapply errMsgP_notAuthnDesc_errVarIs go_etcd_io.etcd.server.v3.etcdserver.errors.ErrTimeout
          (by unfold go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs; simp) _ $$ Pe Hb
      · iapply errMsgP_notAuthnDesc_errVarIs
          go_etcd_io.etcd.server.v3.etcdserver.errors.ErrTimeoutDueToLeaderFail
          (by unfold go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs; simp) _ $$ Pe Hc
      · iapply errMsgP_notAuthnDesc_errVarIs
          go_etcd_io.etcd.server.v3.etcdserver.errors.ErrTimeoutDueToConnectionLost
          (by unfold go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs; simp) _ $$ Pe Hd
    · iapply errMsgP_notAuthnDesc_errVarIs go_etcd_io.etcd.server.v3.etcdserver.errors.ErrStopped
        (by unfold go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs; simp) _ $$ Pe H7

open Iris.ProofMode in
/-- **An error `Range` returns other than mvcc's two** (`rangeErrOut`'s last three cases; k8s etcd3
7c-2 part 2, S5): neither of mvcc's read errors (the variables' message cells differ, or, for the
`rangeKeys` wrap, its description), and, passed through by `togRPCError` (`ctxPassed`), of a
description that is neither read error's gRPC one (a context error's, `ctxDescP`; the
`rangeKeys` wrap's prefix). -/
theorem rangeErrOther_facts (P : GoString → Prop) (hP : ∀ s, P (go!"rangeKeys: " ++ s)) (e kf kc : GoInterface)
    (hne : e ≠ GoInterface.nil) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc ⊢
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth -∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors -∗
      ctxDescP P -∗
      (globalAddr go_etcd_io.etcd.server.v3.storage.mvcc.ErrFutureRev ↦□ kf : IProp GF) -∗
      (globalAddr go_etcd_io.etcd.server.v3.storage.mvcc.ErrCompacted ↦□ kc : IProp GF) -∗
      (authErrVarIs e ∨ readErrIs e ∨ mvcc.rangeKeysErr e) -∗
      ⌜e ≠ kf ∧ e ≠ kc⌝ ∗ (ctxPassed e -∗ ∃ m : GoString, go_etcd_io.etcd.cache.v3.descIs e m ∗
        ⌜P m⌝) := by
  iintro #Pm #Pa #Pe #Hcd #Hkf #Hkc #H
  ihave #Hm : (go_etcd_io.etcd.server.v3.storage.mvcc.mvccInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Pm
  icases Hm with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, #CC, #CF, -⟩
  -- a context value passed through has a context error's description
  iunfold ctxDescP at Hcd
  ihave #Hcx := Hcd
  icases H with (#Hau | #Hrd | #Hk)
  · -- an auth package variable
    iunfold authErrVarIs at Hau
    icases Hau with (%Hn | ⟨%g, %ea, %Hg, #Hge, %He⟩)
    · exact absurd Hn hne
    subst He
    ihave #Ha : (go_etcd_io.etcd.server.v3.auth.authInit : IProp GF) $$ []
    · iapply isPkgInit_access $$ Pa
    icases Ha with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, #HAC, -⟩
    ihave #HapF := EtcdGrove.errVarApart_cells go_etcd_io.etcd.server.v3.storage.mvcc.ErrFutureRev
      go!"mvcc: required revision is a future revision" go_etcd_io.etcd.server.v3.auth.authErrMsgs
      (go_etcd_io.etcd.server.v3.auth.authErrMsgs_ne_of _ (by decide)) $$ CF HAC
    ihave #HapC := EtcdGrove.errVarApart_cells go_etcd_io.etcd.server.v3.storage.mvcc.ErrCompacted
      go!"mvcc: required revision has been compacted" go_etcd_io.etcd.server.v3.auth.authErrMsgs
      (go_etcd_io.etcd.server.v3.auth.authErrMsgs_ne_of _ (by decide)) $$ CC HAC
    ihave #AF := HapF $$ %g %(authErrVarNames_sub Hg.1)
    ihave #AC := HapC $$ %g %(authErrVarNames_sub Hg.1)
    iunfold EtcdGrove.errVarApart at AF AC
    icases AF with ⟨%f1, %f2, #F1, #F2, %Hf⟩
    icases AC with ⟨%c1, %c2, #C1, #C2, %Hc⟩
    icombine Hkf F1 gives %h1
    icombine Hge F2 gives %h2
    icombine Hkc C1 gives %h3
    icombine Hge C2 gives %h4
    isplitr
    · ipureintro
      constructor
      · intro h; apply Hf; rw [h] at h2; rw [h1] at h2; cases h2; rfl
      · intro h; apply Hc; rw [h] at h4; rw [h3] at h4; cases h4; rfl
    iintro #Hp
    iunfold ctxPassed at Hp
    ihave #Hx := Hp $$ %ea %(And.intro rfl ⟨Hg.2.2.1, Hg.2.2.2.1⟩)
    iapply Hcx $$ Hx
  · -- the read index's
    iunfold readErrIs at Hrd
    ihave #Hei : (go_etcd_io.etcd.server.v3.etcdserver.errors.errorsInit : IProp GF) $$ []
    · iapply isPkgInit_access $$ Pe
    icases Hei with ⟨-, #Hev, #Hcells⟩
    -- an `etcdserver` error variable: apart from mvcc's, an `errors.New` leaf
    ihave #Hvar : iprop(□ ∀ (X m : GoString), ⌜(X, m) ∈ go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs⌝ -∗
        (globalAddr X ↦□ e : IProp GF) -∗
        ⌜e ≠ kf ∧ e ≠ kc⌝ ∗ (ctxPassed e -∗ ∃ m : GoString, go_etcd_io.etcd.cache.v3.descIs e m ∗
          ⌜P m⌝)) $$ []
    · iintro !> %X %m %hm #HX
      ihave #HapF := EtcdGrove.errVarApart_cells go_etcd_io.etcd.server.v3.storage.mvcc.ErrFutureRev
        go!"mvcc: required revision is a future revision" go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs
        (errorsMsgs_ne_of _ (by simp only [go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs,
          List.map_cons, List.map_nil]; decide)) $$ CF Hcells
      ihave #HapC := EtcdGrove.errVarApart_cells go_etcd_io.etcd.server.v3.storage.mvcc.ErrCompacted
        go!"mvcc: required revision has been compacted" go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs
        (errorsMsgs_ne_of _ (by simp only [go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs,
          List.map_cons, List.map_nil]; decide)) $$ CC Hcells
      ihave #AF := HapF $$ %X %(List.mem_map_of_mem (f := Prod.fst) hm)
      ihave #AC := HapC $$ %X %(List.mem_map_of_mem (f := Prod.fst) hm)
      iunfold EtcdGrove.errVarApart at AF AC
      icases AF with ⟨%f1, %f2, #F1, #F2, %Hf⟩
      icases AC with ⟨%c1, %c2, #C1, #C2, %Hc⟩
      icombine Hkf F1 gives %h1
      icombine HX F2 gives %h2
      icombine Hkc C1 gives %h3
      icombine HX C2 gives %h4
      ihave #Hnv := EtcdGrove.errorsNewVars_mem hm $$ Hev
      iunfold EtcdGrove.errorsNewVar at Hnv
      icases Hnv with ⟨%x, #Hx, -⟩
      icombine HX Hx gives %h5
      isplitr
      · ipureintro
        constructor
        · intro h; apply Hf; rw [h] at h2; rw [h1] at h2; cases h2; rfl
        · intro h; apply Hc; rw [h] at h4; rw [h3] at h4; cases h4; rfl
      iintro #Hp
      iunfold ctxPassed at Hp
      have hl := EtcdGrove.errorString_errLeaf x
      ihave #Hx' := Hp $$ %(⟨go.GoType.PointerType _root_.Perennial.errors.errorString.ty, #x⟩ : GoInterfaceOk)
        %(And.intro h5 ⟨hl.2.1, hl.2.2.1⟩)
      iapply Hcx $$ Hx'
    icases Hrd with (%Hn | #Hc | #Hs | #Hl | #Ht)
    · exact absurd Hn hne
    · -- a context's value: apart from mvcc's (`Canceled`: its message cell; `DeadlineExceeded`: its
      -- type)
      ihave #Hc' := Hc
      iunfold context.isCtxErr at Hc'
      icases Hc' with (⟨#HcV, %x, %hx, #Hs⟩ | ⟨#HdV, %hv⟩)
      · ihave #Ccn : (EtcdGrove.errVarCell _root_.Perennial.context.Canceled go!"context canceled" : IProp GF) $$ []
        · iunfold EtcdGrove.errVarCell
          iexists x
          rw [← hx]
          iframe HcV
          iunfold EtcdGrove.errStrCell
          iexact Hs
        ihave #AF := EtcdGrove.errVarApart_of _ _ _ _ (by decide) $$ Ccn CF
        ihave #AC := EtcdGrove.errVarApart_of _ _ _ _ (by decide) $$ Ccn CC
        iunfold EtcdGrove.errVarApart at AF AC
        icases AF with ⟨%f1, %f2, #F1, #F2, %Hf⟩
        icases AC with ⟨%c1, %c2, #C1, #C2, %Hc2⟩
        icombine HcV F1 gives %h1
        icombine Hkf F2 gives %h2
        icombine HcV C1 gives %h3
        icombine Hkc C2 gives %h4
        isplitr
        · ipureintro
          constructor
          · intro h; apply Hf; rw [← h] at h2; rw [h1] at h2; cases h2; rfl
          · intro h; apply Hc2; rw [← h] at h4; rw [h3] at h4; cases h4; rfl
        iintro -
        iapply Hcx $$ [HcV]
        ileft; iexact HcV
      · ihave #Hnf := errorsNewVar_of_errVarCell _ _ $$ CF
        ihave #Hnc := errorsNewVar_of_errVarCell _ _ $$ CC
        iunfold EtcdGrove.errorsNewVar at Hnf Hnc
        icases Hnf with ⟨%y, #Hy, -⟩
        icases Hnc with ⟨%z, #Hz, -⟩
        icombine Hkf Hy gives %h1
        icombine Hkc Hz gives %h2
        isplitr
        · ipureintro
          constructor
          · intro h; rw [h, h1] at hv
            injection hv with hv'; injection hv' with ht _
            exact _root_.Perennial.context.deadlineExceededError_ne_ptr _ ht.symm
          · intro h; rw [h, h2] at hv
            injection hv with hv'; injection hv' with ht _
            exact _root_.Perennial.context.deadlineExceededError_ne_ptr _ ht.symm
        iintro -
        iapply Hcx $$ [HdV]
        iright; iexact HdV
    · iapply Hvar $$ %go_etcd_io.etcd.server.v3.etcdserver.errors.ErrStopped %go!"etcdserver: server stopped"
        %(by unfold go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs; mem_tac) Hs
    · iapply Hvar $$ %go_etcd_io.etcd.server.v3.etcdserver.errors.ErrLeaderChanged %go!"etcdserver: leader changed"
        %(by unfold go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs; mem_tac) Hl
    · iapply Hvar $$ %go_etcd_io.etcd.server.v3.etcdserver.errors.ErrTimeout %go!"etcdserver: request timed out"
        %(by unfold go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs; mem_tac) Ht
  · -- the `rangeKeys` wrap: Go's `*fmt.wrapError` (its description's prefix) or Perennial's model's
    -- `*errors.errorString` (its message cell; H0, 2026-11-18)
    iunfold mvcc.rangeKeysErr at Hk
    icases Hk with ⟨-, ⟨%ii, %inner, %Hii, #Hw, -⟩, -⟩
    subst Hii
    iunfold EtcdGrove.fmt.errorfWrapIs at Hw
    icases Hw with (#HM | #HW)
    · -- the model's: apart from mvcc's variables (the cells' messages differ), a leaf
      iunfold EtcdGrove.fmt.modelErrIs at HM
      icases HM with ⟨%y, %Hy, %s, #Hc, -⟩
      subst Hy
      iunfold EtcdGrove.errVarCell at CF CC
      icases CF with ⟨%xf, #HF, #CFc⟩
      icases CC with ⟨%xc, #HC, #CCc⟩
      icombine Hkf HF gives %h1
      icombine Hkc HC gives %h2
      subst h1 h2
      ihave %Hyf := EtcdGrove.errStrCell_ne y xf _ _
        (fun h => absurd (congrArg List.head? h) (by simp)) $$ Hc CFc
      ihave %Hyc := EtcdGrove.errStrCell_ne y xc _ _
        (fun h => absurd (congrArg List.head? h) (by simp)) $$ Hc CCc
      isplitr
      · ipureintro
        constructor
        · intro h; apply Hyf; injection h with h; injection h with _ hv
          exact go.intoVal_inj (V := Loc) hv
        · intro h; apply Hyc; injection h with h; injection h with _ hv
          exact go.intoVal_inj (V := Loc) hv
      iintro #Hp
      iunfold ctxPassed at Hp
      have hl := EtcdGrove.errorString_errLeaf y
      ihave #Hx' := Hp $$ %(⟨go.GoType.PointerType _root_.Perennial.errors.errorString.ty, #y⟩ : GoInterfaceOk)
        %(And.intro rfl ⟨hl.2.1, hl.2.2.1⟩)
      iapply Hcx $$ Hx'
    -- Go's: its description starts with the format's prefix; an `Unwrap` method, which mvcc's
    -- `*errors.errorString` variables have not
    ihave ⟨%s, #Hds⟩ := go_etcd_io.etcd.cache.v3.wrapErrIs_descIs _ _ _ $$ HW
    iunfold EtcdGrove.fmt.wrapErrIs at HW
    icases HW with ⟨%Hm, -, -⟩
    iunfold EtcdGrove.errVarCell at CF CC
    icases CF with ⟨%xf, #HF, -⟩
    icases CC with ⟨%xc, #HC, -⟩
    icombine Hkf HF gives %h1
    icombine Hkc HC gives %h2
    subst h1 h2
    isplitr
    · ipureintro
      constructor
      · intro h; simp only [interface.mkOk] at h; injection h with h; subst h
        exact absurd Hm.2.1 (EtcdGrove.ErrorStringLeaf.leaf #xf).2.1
      · intro h; simp only [interface.mkOk] at h; injection h with h; subst h
        exact absurd Hm.2.1 (EtcdGrove.ErrorStringLeaf.leaf #xc).2.1
    iintro -
    iexists _
    iframe Hds
    ipureintro
    exact hP _

open Iris.ProofMode in
/-- **mvcc's two read errors are not `errors.ErrKeyNotFound`** (kvscw, #84): their message cells
differ. -/
theorem mvccReadErrs_ne_keyNotFound (kf kc kn : GoInterface) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc ⊢
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors -∗
      (globalAddr go_etcd_io.etcd.server.v3.storage.mvcc.ErrFutureRev ↦□ kf : IProp GF) -∗
      (globalAddr go_etcd_io.etcd.server.v3.storage.mvcc.ErrCompacted ↦□ kc : IProp GF) -∗
      (globalAddr go_etcd_io.etcd.server.v3.etcdserver.errors.ErrKeyNotFound ↦□ kn : IProp GF) -∗ ⌜kf ≠ kn ∧ kc ≠ kn⌝ := by
  iintro #Pm #Pe #Hkf #Hkc #Hkn
  ihave #CK := errKeyNotFound_cell $$ Pe
  ihave #Hm : (go_etcd_io.etcd.server.v3.storage.mvcc.mvccInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Pm
  icases Hm with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, #CC, #CF, -⟩
  ihave %h1 := errVarCell_val_ne _ _ _ _ (by decide) kf kn $$ CF CK Hkf Hkn
  ihave %h2 := errVarCell_val_ne _ _ _ _ (by decide) kc kn $$ CC CK Hkc Hkn
  ipureintro; exact ⟨h1, h2⟩

open Iris.ProofMode in
/-- **`Range`'s other errors are not `errors.ErrKeyNotFound`** (kvscw, #84; `rangeErrOut`'s last three
cases, as `rangeErrOther_facts` for mvcc's two): an auth variable, the read index's (a context error,
`ErrStopped`, `ErrLeaderChanged`, `ErrTimeout`), the `rangeKeys` wrap. -/
theorem rangeErrOther_ne_keyNotFound (e kn : GoInterface) (hne : e ≠ GoInterface.nil) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ⊢
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors -∗
      (globalAddr go_etcd_io.etcd.server.v3.etcdserver.errors.ErrKeyNotFound ↦□ kn : IProp GF) -∗
      (authErrVarIs e ∨ readErrIs e ∨ mvcc.rangeKeysErr e) -∗ ⌜e ≠ kn⌝ := by
  iintro #Pa #Pe #Hkn #H
  ihave #CK := errKeyNotFound_cell $$ Pe
  ihave #Hei : (go_etcd_io.etcd.server.v3.etcdserver.errors.errorsInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Pe
  icases Hei with ⟨-, -, #Hcells⟩
  icases H with (#Hau | #Hrd | #Hk)
  · -- an auth package variable
    iunfold authErrVarIs at Hau
    icases Hau with (%Hn | ⟨%g, %ea, %Hg, #Hge, %He⟩)
    · exact absurd Hn hne
    subst He
    ihave #Ha : (go_etcd_io.etcd.server.v3.auth.authInit : IProp GF) $$ []
    · iapply isPkgInit_access $$ Pa
    icases Ha with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, #HAC, -⟩
    obtain ⟨⟨g', m⟩, hmem, rfl⟩ := List.mem_map.1 (authErrVarNames_sub Hg.1)
    ihave #Cg := EtcdGrove.errVarCells_mem hmem $$ HAC
    iapply errVarCell_val_ne _ _ _ _ (fun h => go_etcd_io.etcd.server.v3.auth.authErrMsgs_ne_of _
      (by decide) _ hmem h) _ kn $$ Cg CK Hge Hkn
  · -- the read index's
    iunfold readErrIs at Hrd
    icases Hrd with (%Hn | #Hc | #Hs | #Hl | #Ht)
    · exact absurd Hn hne
    · -- a context's value: `Canceled` (its message cell), `DeadlineExceeded` (its type)
      iunfold context.isCtxErr at Hc
      icases Hc with (⟨#HcV, %x, %hx, #Hs⟩ | ⟨#HdV, %hv⟩)
      · ihave #Ccn : (EtcdGrove.errVarCell _root_.Perennial.context.Canceled go!"context canceled" : IProp GF) $$ []
        · iunfold EtcdGrove.errVarCell
          iexists x
          rw [← hx]
          iframe HcV
          iunfold EtcdGrove.errStrCell
          iexact Hs
        iapply errVarCell_val_ne _ _ _ _ (by decide) _ kn $$ Ccn CK HcV Hkn
      · ihave #Hnk := errorsNewVar_of_errVarCell _ _ $$ CK
        iunfold EtcdGrove.errorsNewVar at Hnk
        icases Hnk with ⟨%y, #Hy, -⟩
        icombine Hkn Hy gives %h1
        ipureintro
        intro h; rw [h, h1] at hv
        injection hv with hv'; injection hv' with ht _
        exact _root_.Perennial.context.deadlineExceededError_ne_ptr _ ht.symm
    · ihave #CX := EtcdGrove.errVarCells_mem (l := go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs)
        (X := go_etcd_io.etcd.server.v3.etcdserver.errors.ErrStopped) (m := go!"etcdserver: server stopped")
        (by unfold go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs; mem_tac) $$ Hcells
      iapply errVarCell_val_ne _ _ _ _ (by decide) _ kn $$ CX CK Hs Hkn
    · ihave #CX := EtcdGrove.errVarCells_mem (l := go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs)
        (X := go_etcd_io.etcd.server.v3.etcdserver.errors.ErrLeaderChanged) (m := go!"etcdserver: leader changed")
        (by unfold go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs; mem_tac) $$ Hcells
      iapply errVarCell_val_ne _ _ _ _ (by decide) _ kn $$ CX CK Hl Hkn
    · ihave #CX := EtcdGrove.errVarCells_mem (l := go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs)
        (X := go_etcd_io.etcd.server.v3.etcdserver.errors.ErrTimeout) (m := go!"etcdserver: request timed out")
        (by unfold go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs; mem_tac) $$ Hcells
      iapply errVarCell_val_ne _ _ _ _ (by decide) _ kn $$ CX CK Ht Hkn
  · -- the `rangeKeys` wrap: the model's `*errors.errorString` (its message cell), Go's
    -- `*fmt.wrapError` (an `Unwrap` method)
    iunfold mvcc.rangeKeysErr at Hk
    icases Hk with ⟨-, ⟨%ii, %inner, %Hii, #Hw, -⟩, -⟩
    subst Hii
    iunfold EtcdGrove.fmt.errorfWrapIs at Hw
    iunfold EtcdGrove.errVarCell at CK
    icases CK with ⟨%xk, #HK, #CKc⟩
    icombine Hkn HK gives %h1
    subst h1
    icases Hw with (#HM | #HW)
    · iunfold EtcdGrove.fmt.modelErrIs at HM
      icases HM with ⟨%y, %Hy, %s, #Hc, -⟩
      subst Hy
      ihave %Hyk := EtcdGrove.errStrCell_ne y xk _ _
        (fun h => absurd (congrArg List.head? h) (by simp)) $$ Hc CKc
      ipureintro
      intro h; apply Hyk; injection h with h; injection h with _ hv
      exact go.intoVal_inj (V := Loc) hv
    iunfold EtcdGrove.fmt.wrapErrIs at HW
    icases HW with ⟨%Hm, -, -⟩
    ipureintro
    intro h; simp only [interface.mkOk] at h; injection h with h; subst h
    exact absurd Hm.2.1 (EtcdGrove.ErrorStringLeaf.leaf #xk).2.1


open Iris.ProofMode in
/-- **`Range`'s other errors are not `auth.ErrAuthNotEnabled`** (#84 part 2 F1; `rangeErrOut`'s last three
cases, as `rangeErrOther_ne_keyNotFound`): an auth variable, the read index's (a context error,
`ErrStopped`, `ErrLeaderChanged`, `ErrTimeout`), the `rangeKeys` wrap. -/
theorem rangeErrOther_ne_authNotEnabled (e kn : GoInterface) (hne : e ≠ GoInterface.nil) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ⊢
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors -∗
      (globalAddr go_etcd_io.etcd.server.v3.auth.ErrAuthNotEnabled ↦□ kn : IProp GF) -∗
      (authErrVarIs e ∨ readErrIs e ∨ mvcc.rangeKeysErr e) -∗ ⌜e ≠ kn⌝ := by
  iintro #Pa #Pe #Hkn #H
  ihave #HaI : (go_etcd_io.etcd.server.v3.auth.authInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Pa
  icases HaI with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, #HAC0, -⟩
  ihave #CK := EtcdGrove.errVarCells_mem (l := go_etcd_io.etcd.server.v3.auth.authErrMsgs)
    (X := go_etcd_io.etcd.server.v3.auth.ErrAuthNotEnabled) (m := go!"auth: authentication is not enabled")
    (by unfold go_etcd_io.etcd.server.v3.auth.authErrMsgs; mem_tac) $$ HAC0
  ihave #Hei : (go_etcd_io.etcd.server.v3.etcdserver.errors.errorsInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Pe
  icases Hei with ⟨-, -, #Hcells⟩
  icases H with (#Hau | #Hrd | #Hk)
  · -- an auth package variable
    iunfold authErrVarIs at Hau
    icases Hau with (%Hn | ⟨%g, %ea, %Hg, #Hge, %He⟩)
    · exact absurd Hn hne
    subst He
    ihave #Ha : (go_etcd_io.etcd.server.v3.auth.authInit : IProp GF) $$ []
    · iapply isPkgInit_access $$ Pa
    icases Ha with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, #HAC, -⟩
    obtain ⟨⟨g', m⟩, hmem, rfl⟩ := List.mem_map.1 (authErrVarNames_sub Hg.1)
    ihave #Cg := EtcdGrove.errVarCells_mem hmem $$ HAC
    iapply errVarCell_val_ne _ _ _ _ (authErrMsgs_msg_ne_ANE hmem (mem_authErrVarNames.1 Hg.1).2)
      _ kn $$ Cg CK Hge Hkn
  · -- the read index's
    iunfold readErrIs at Hrd
    icases Hrd with (%Hn | #Hc | #Hs | #Hl | #Ht)
    · exact absurd Hn hne
    · -- a context's value: `Canceled` (its message cell), `DeadlineExceeded` (its type)
      iunfold context.isCtxErr at Hc
      icases Hc with (⟨#HcV, %x, %hx, #Hs⟩ | ⟨#HdV, %hv⟩)
      · ihave #Ccn : (EtcdGrove.errVarCell _root_.Perennial.context.Canceled go!"context canceled" : IProp GF) $$ []
        · iunfold EtcdGrove.errVarCell
          iexists x
          rw [← hx]
          iframe HcV
          iunfold EtcdGrove.errStrCell
          iexact Hs
        iapply errVarCell_val_ne _ _ _ _ (by decide) _ kn $$ Ccn CK HcV Hkn
      · ihave #Hnk := errorsNewVar_of_errVarCell _ _ $$ CK
        iunfold EtcdGrove.errorsNewVar at Hnk
        icases Hnk with ⟨%y, #Hy, -⟩
        icombine Hkn Hy gives %h1
        ipureintro
        intro h; rw [h, h1] at hv
        injection hv with hv'; injection hv' with ht _
        exact _root_.Perennial.context.deadlineExceededError_ne_ptr _ ht.symm
    · ihave #CX := EtcdGrove.errVarCells_mem (l := go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs)
        (X := go_etcd_io.etcd.server.v3.etcdserver.errors.ErrStopped) (m := go!"etcdserver: server stopped")
        (by unfold go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs; mem_tac) $$ Hcells
      iapply errVarCell_val_ne _ _ _ _ (by decide) _ kn $$ CX CK Hs Hkn
    · ihave #CX := EtcdGrove.errVarCells_mem (l := go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs)
        (X := go_etcd_io.etcd.server.v3.etcdserver.errors.ErrLeaderChanged) (m := go!"etcdserver: leader changed")
        (by unfold go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs; mem_tac) $$ Hcells
      iapply errVarCell_val_ne _ _ _ _ (by decide) _ kn $$ CX CK Hl Hkn
    · ihave #CX := EtcdGrove.errVarCells_mem (l := go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs)
        (X := go_etcd_io.etcd.server.v3.etcdserver.errors.ErrTimeout) (m := go!"etcdserver: request timed out")
        (by unfold go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs; mem_tac) $$ Hcells
      iapply errVarCell_val_ne _ _ _ _ (by decide) _ kn $$ CX CK Ht Hkn
  · -- the `rangeKeys` wrap: the model's `*errors.errorString` (its message cell), Go's
    -- `*fmt.wrapError` (an `Unwrap` method)
    iunfold mvcc.rangeKeysErr at Hk
    icases Hk with ⟨-, ⟨%ii, %inner, %Hii, #Hw, -⟩, -⟩
    subst Hii
    iunfold EtcdGrove.fmt.errorfWrapIs at Hw
    iunfold EtcdGrove.errVarCell at CK
    icases CK with ⟨%xk, #HK, #CKc⟩
    icombine Hkn HK gives %h1
    subst h1
    icases Hw with (#HM | #HW)
    · iunfold EtcdGrove.fmt.modelErrIs at HM
      icases HM with ⟨%y, %Hy, %s, #Hc, -⟩
      subst Hy
      ihave %Hyk := EtcdGrove.errStrCell_ne y xk _ _
        (fun h => absurd (congrArg List.head? h) (by simp)) $$ Hc CKc
      ipureintro
      intro h; apply Hyk; injection h with h; injection h with _ hv
      exact go.intoVal_inj (V := Loc) hv
    iunfold EtcdGrove.fmt.wrapErrIs at HW
    icases HW with ⟨%Hm, -, -⟩
    ipureintro
    intro h; simp only [interface.mkOk] at h; injection h with h; subst h
    exact absurd Hm.2.1 (EtcdGrove.ErrorStringLeaf.leaf #xk).2.1
open Iris.ProofMode in
/-- **raft's `ErrStopped` and `ErrProposalDropped` message cells** (kvscw P2, #84): from raft's
package facts. -/
theorem raftPropErrCells :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3 ⊢
      EtcdGrove.errVarCell go_etcd_io.raft.v3.ErrStopped go!"raft: stopped" ∗
      EtcdGrove.errVarCell go_etcd_io.raft.v3.ErrProposalDropped go!"raft proposal dropped" := by
  iintro #Praft
  ihave #Hrinit := go_etcd_io.raft.v3.isInitialized_access $$ Praft
  unfold go_etcd_io.raft.v3.isInitialized
  icases Hrinit with ⟨%e1, %e2, %e3, %e4, %e5, %_, %_, %_, %_, %_, #Hrinit⟩
  iNamed Hrinit
  isplitl
  · iexact ErrStoppedCell
  · iexact ErrPropDroppedCell

/-- A literal message is `kvMsgOk`. -/
local macro "kvok_tac" : tactic => `(tactic| (unfold kvMsgOk authnNeverDescs go_etcd_io.etcd.cache.v3.permissionDeniedDesc go_etcd_io.etcd.cache.v3.userEmptyDesc go_etcd_io.etcd.cache.v3.kvRefusalDescs go_etcd_io.etcd.cache.v3.keyNotFoundDesc go_etcd_io.etcd.cache.v3.dupKeyDesc go_etcd_io.etcd.cache.v3.tooManyOpsDesc; decide))

/-- **The messages of `propErrVars`**: each an `etcdserver/errors` message other than the key-not-found
one, and no KV refusal's, denial's or empty user's description (`kvMsgOk`). -/
theorem propErrVars_msg (X : GoString) (hX : X ∈ propErrVars) :
    ∃ m, (X, m) ∈ go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs ∧ m ≠ go!"etcdserver: key not found" ∧
      kvMsgOk m := by
  simp only [propErrVars, List.mem_cons, List.not_mem_nil, or_false] at hX
  rcases hX with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨go!"etcdserver: too many requests", by unfold go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs; mem_tac,
      by decide, by kvok_tac⟩
  · exact ⟨go!"etcdserver: request is too large", by unfold go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs; mem_tac,
      by decide, by kvok_tac⟩
  · exact ⟨go!"etcdserver: server stopped", by unfold go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs; mem_tac,
      by decide, by kvok_tac⟩
  · exact ⟨go!"etcdserver: request cancelled", by unfold go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs; mem_tac,
      by decide, by kvok_tac⟩
  · exact ⟨go!"etcdserver: request timed out", by unfold go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs; mem_tac,
      by decide, by kvok_tac⟩
  · exact ⟨go!"etcdserver: request timed out, possibly due to previous leader failure", by unfold go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs; mem_tac,
      by decide, by kvok_tac⟩
  · exact ⟨go!"etcdserver: request timed out, possibly due to connection lost", by unfold go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs; mem_tac,
      by decide, by kvok_tac⟩

open Iris.ProofMode in
/-- **A proposal's failure is not `errors.ErrKeyNotFound`** (kvscw P2, #84): each of `propErrIs`'
errors differs from it, by its message cell (raft's two, `etcdserver/errors`' own, the auth
package's, `context.Canceled`), or its type (`DeadlineExceeded`, protobuf's marshal errors). -/
theorem propErrIs_ne_keyNotFound (e kn : GoInterface) (hne : e ≠ GoInterface.nil) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3 ⊢
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth -∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors -∗
      (globalAddr go_etcd_io.etcd.server.v3.etcdserver.errors.ErrKeyNotFound ↦□ kn : IProp GF) -∗
      propErrIs e -∗ ⌜e ≠ kn⌝ := by
  iintro #Pr #Pa #Pe #Hkn #H
  ihave #CK := errKeyNotFound_cell $$ Pe
  ihave #Hei : (go_etcd_io.etcd.server.v3.etcdserver.errors.errorsInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Pe
  icases Hei with ⟨-, -, #Hcells⟩
  iunfold propErrIs at H
  icases H with (#Hn | #Hau | ⟨%Hm, -⟩ | ⟨%X, %HX, #HXe⟩)
  · iunfold raftPropErrIs at Hn
    icases Hn with (%Hn | #Hs | #Hd | #Hc)
    · exact absurd Hn hne
    · ihave ⟨#CS, -⟩ := raftPropErrCells $$ Pr
      iapply errVarCell_val_ne _ _ _ _ (by decide) _ kn $$ CS CK Hs Hkn
    · ihave ⟨-, #CD⟩ := raftPropErrCells $$ Pr
      iapply errVarCell_val_ne _ _ _ _ (by decide) _ kn $$ CD CK Hd Hkn
    · iapply rangeErrOther_ne_keyNotFound e kn hne $$ Pa Pe Hkn
      iright; ileft
      iunfold readErrIs
      iright; ileft; iexact Hc
  · iapply rangeErrOther_ne_keyNotFound e kn hne $$ Pa Pe Hkn
    ileft; iexact Hau
  · iunfold EtcdGrove.errVarCell at CK
    icases CK with ⟨%xk, #HK, -⟩
    icombine Hkn HK gives %h1
    subst h1
    ipureintro
    rcases Hm with Hm | ⟨t, l, Hm, ht⟩
    · subst Hm; intro h; injection h with h; injection h with h
      unfold google_golang_org.protobuf.internal.impl.errInvalidUTF8.ty at h; cases h
    · subst Hm; intro h; injection h with h; injection h with h
      injection h with h; exact ht h
  · obtain ⟨m, hm, hm1, -⟩ := propErrVars_msg X HX
    ihave #CX := EtcdGrove.errVarCells_mem hm $$ Hcells
    iapply errVarCell_val_ne _ _ _ _ hm1 _ kn $$ CX CK HXe Hkn

open Iris.ProofMode in
/-- **An auth package error's `Error()` is no KV refusal's, denial's or empty user's description** (`auth: …`; kvscw, #84). -/
theorem errMsgP_of_authErrVarIs (e : GoInterface) (hne : e ≠ GoInterface.nil) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ⊢
      authErrVarIs e -∗ errMsgP e kvMsgOk := by
  iintro #Pa #Hau
  iunfold authErrVarIs at Hau
  icases Hau with (%Hn | ⟨%g, %ea, %Hg, #Hge, %He⟩)
  · exact absurd Hn hne
  subst He
  obtain ⟨⟨g', m⟩, hmem, rfl⟩ := List.mem_map.1 (authErrVarNames_sub Hg.1)
  ihave #Ha : (go_etcd_io.etcd.server.v3.auth.authInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Pa
  icases Ha with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, #HAC, -⟩
  ihave #Hcell := EtcdGrove.errVarCells_mem hmem $$ HAC
  ihave #Hnv := errorsNewVar_of_errVarCell _ _ $$ Hcell
  have hm1 : kvMsgOk m := by
    refine ⟨?_, notNever_of _ ?_ ?_⟩
    rotate_left
    · intro h
      exact go_etcd_io.etcd.server.v3.auth.authErrMsgs_ne_of _
        (by unfold go_etcd_io.etcd.cache.v3.permissionDeniedDesc; decide) _ hmem h
    · intro h
      exact go_etcd_io.etcd.server.v3.auth.authErrMsgs_ne_of _
        (by unfold go_etcd_io.etcd.cache.v3.userEmptyDesc; decide) _ hmem h
    intro h
    simp only [go_etcd_io.etcd.cache.v3.kvRefusalDescs, List.mem_cons, List.not_mem_nil,
      or_false] at h
    rcases h with h | h | h
    · exact go_etcd_io.etcd.server.v3.auth.authErrMsgs_ne_of _
        (by unfold go_etcd_io.etcd.cache.v3.keyNotFoundDesc; decide) _ hmem h
    · exact go_etcd_io.etcd.server.v3.auth.authErrMsgs_ne_of _
        (by unfold go_etcd_io.etcd.cache.v3.dupKeyDesc; decide) _ hmem h
    · exact go_etcd_io.etcd.server.v3.auth.authErrMsgs_ne_of _
        (by unfold go_etcd_io.etcd.cache.v3.tooManyOpsDesc; decide) _ hmem h
  iapply errMsgP_of_newVar _ _ _ hm1 $$ Hnv Hge

open Iris.ProofMode in
/-- **A proposal's failure's `Error()` is no KV refusal's, denial's or empty user's description** (kvscw P2, #84): raft's
(`raft: …`), the context's (`context …`), the auth package's (`auth: …`), protobuf's marshal
errors' (`proto.marshalErrMsg`), `etcdserver/errors`' own (`etcdserver: …`, none of the three). So
`togRPCError`'s fallback never makes a KV refusal's description of it. -/
theorem errMsgP_of_propErrIs (e : GoInterface) (hne : e ≠ GoInterface.nil) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3 ⊢
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth -∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors -∗
      propErrIs e -∗ errMsgP e kvMsgOk := by
  iintro #Pr #Pa #Pe #H
  ihave #Hei : (go_etcd_io.etcd.server.v3.etcdserver.errors.errorsInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Pe
  icases Hei with ⟨-, #Hev, -⟩
  iunfold propErrIs at H
  icases H with (#Hn | #Hau | ⟨%Hm, #HM, -⟩ | ⟨%X, %HX, #HXe⟩)
  · iunfold raftPropErrIs at Hn
    icases Hn with (%Hn | #Hs | #Hd | #Hc)
    · exact absurd Hn hne
    · ihave ⟨#CS, -⟩ := raftPropErrCells $$ Pr
      ihave #Hnv := errorsNewVar_of_errVarCell _ _ $$ CS
      iapply errMsgP_of_newVar _ _ _ (by kvok_tac) $$ Hnv Hs
    · ihave ⟨-, #CD⟩ := raftPropErrCells $$ Pr
      ihave #Hnv := errorsNewVar_of_errVarCell _ _ $$ CD
      iapply errMsgP_of_newVar _ _ _ (by kvok_tac) $$ Hnv Hd
    · iapply errMsgP_of_isCtxErr _ (by kvok_tac) $$ Hc
  · iapply errMsgP_of_authErrVarIs e hne $$ Pa Hau
  · iapply errMsgP_mono _ _ _ ?_ $$ HM
    intro m hm
    rcases hm with rfl | ⟨s, rfl⟩
    · kvok_tac
    · exact kvMsgOk_of_prefix go!"proto:" s (by unfold authnNeverDescs go_etcd_io.etcd.cache.v3.permissionDeniedDesc go_etcd_io.etcd.cache.v3.userEmptyDesc go_etcd_io.etcd.cache.v3.kvRefusalDescs go_etcd_io.etcd.cache.v3.keyNotFoundDesc go_etcd_io.etcd.cache.v3.dupKeyDesc go_etcd_io.etcd.cache.v3.tooManyOpsDesc; decide)
  · obtain ⟨m, hm, -, hm2⟩ := propErrVars_msg X HX
    ihave #Hnv := EtcdGrove.errorsNewVars_mem hm $$ Hev
    iapply errMsgP_of_newVar _ _ _ hm2 $$ Hnv HXe

open Iris.ProofMode in
/-- **A put's apply error's `Error()` is no KV refusal's description, unless it is a key of the
gRPC error map** (kvscw, #84): the corrupt applier's, the quota's, the backend's
(`ErrLeaseNotFound`, `ErrKeyNotFound`) are variables of `grpcErrKeyGlobals`; the auth package's
are `auth: …` (`errMsgP_of_authErrVarIs`). -/
theorem errMsgUnlisted_of_appliedErrPut (E : apply.AEnv GF) (op : OpFull) (hm : apply.HeaderModel)
    (F : mvcc.Log) (err : GoInterface) (hne : err ≠ GoInterface.nil) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ⊢
      appliedErr E (apply.withHeader (irrPut op) hm) F err -∗
      errMsgUnlisted err kvMsgOk := by
  iintro #Pa H
  have Hk : apply.dispatchKind (apply.withHeader (irrPut op) hm) = .put := by
    rw [dispatchKind_withHeader, irrPut_kind]
  iunfold appliedErr at H
  icases H with ⟨%ar, %v, #Hv, %He, Hr⟩
  iunfold resultIs at Hr
  icases Hr with ⟨%Hnn, %y, %y', %out, %Hs, %Hao, Hres, -⟩
  have Hstep := Hs.1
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
  rw [He]
  rcases o with k | ⟨l, ns⟩
  · simp only [apply.putAnswerIs, apply.putOutcomeIs]
    icases Hpo with ⟨-, Hrj⟩
    cases k with
    | corrupt =>
      simp only [apply.rejErrIs]
      iunfold txn.errVarIs at Hrj
      icases Hrj with ⟨%e, #Hc, %Hee⟩
      rw [Hee]
      iapply errMsgUnlisted_of_listed go_etcd_io.etcd.server.v3.etcdserver.errors.ErrCorrupt _ _ (by simp [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.grpcErrKeyGlobals]) $$ Hc
    | noSpace =>
      simp only [apply.rejErrIs]
      iunfold txn.errVarIs at Hrj
      icases Hrj with ⟨%e, #Hc, %Hee⟩
      rw [Hee]
      iapply errMsgUnlisted_of_listed go_etcd_io.etcd.server.v3.etcdserver.errors.ErrNoSpace _ _ (by simp [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.grpcErrKeyGlobals]) $$ Hc
    | auth =>
      simp only [apply.rejErrIs]
      icases Hrj with ⟨%Hn, #Ha⟩
      iunfold authApplyErrIs at Ha
      icases Ha with ⟨-, #Ha⟩
      iapply errMsgUnlisted_of_errMsgP
      iapply errMsgP_of_authErrVarIs _ Hn $$ Pa Ha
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
      simp only [apply.rejErrIs]
      icases Hrj with (Hrj | Hrj)
      · iunfold txn.errVarIs at Hrj
        icases Hrj with ⟨%e, #Hc, %Hee⟩
        rw [Hee]
        iapply errMsgUnlisted_of_listed go_etcd_io.etcd.server.v3.lease.ErrLeaseNotFound _ _ (by simp [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.grpcErrKeyGlobals]) $$ Hc
      · iunfold txn.errVarIs at Hrj
        icases Hrj with ⟨%e, #Hc, %Hee⟩
        rw [Hee]
        iapply errMsgUnlisted_of_listed go_etcd_io.etcd.server.v3.etcdserver.errors.ErrKeyNotFound _ _ (by simp [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.grpcErrKeyGlobals]) $$ Hc
  · simp only [apply.putAnswerIs, apply.putOutcomeIs, apply.noSpaceErrIs]
    icases Hpo with ⟨⟨-, Hns⟩, -⟩
    cases ns
    · simp only [Bool.false_eq_true, ↓reduceIte]
      icases Hns with %h
      exact absurd h hne
    · simp only [↓reduceIte]
      iunfold txn.errVarIs at Hns
      icases Hns with ⟨%e, #Hc, %Hee⟩
      rw [Hee]
      iapply errMsgUnlisted_of_listed go_etcd_io.etcd.server.v3.etcdserver.errors.ErrNoSpace _ _
        (by simp [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.grpcErrKeyGlobals]) $$ Hc

open Iris.ProofMode in
/-- **A transaction's apply error's `Error()` is no KV refusal's description, unless it is a key
of the gRPC error map** (`errMsgUnlisted_of_appliedErrPut`'s; `checkTxn`'s errors, `checkErrIs`,
are variables of `grpcErrKeyGlobals`). -/
theorem errMsgUnlisted_of_appliedErrTxn (E : apply.AEnv GF) (tw : txn.TxnModelW)
    (hm : apply.HeaderModel) (F : mvcc.Log) (err : GoInterface) (hne : err ≠ GoInterface.nil) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ⊢
      appliedErr E (apply.withHeader (irrTxn tw) hm) F err -∗
      errMsgUnlisted err (fun m => m ∉ go_etcd_io.etcd.cache.v3.kvRefusalDescs) := by
  iintro #Pa H
  have Hk : apply.dispatchKind (apply.withHeader (irrTxn tw) hm) = .txn := by
    rw [dispatchKind_withHeader, irrTxn_kind]
  iunfold appliedErr at H
  icases H with ⟨%ar, %v, #Hv, %He, Hr⟩
  iunfold resultIs at Hr
  icases Hr with ⟨%Hnn, %y, %y', %out, %Hs, %Hao, Hres, -⟩
  have Hstep := Hs.1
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
  icases Hans with ⟨%op', %r, %Hop, Hpo⟩
  rw [He]
  rcases o with k | ⟨l, ns⟩
  · simp only [apply.txnAnswerIs, apply.txnOutcomeIs]
    icases Hpo with ⟨-, Hrj⟩
    cases k with
    | corrupt =>
      simp only [apply.rejErrIs]
      iunfold txn.errVarIs at Hrj
      icases Hrj with ⟨%e, #Hc, %Hee⟩
      rw [Hee]
      iapply errMsgUnlisted_of_listed go_etcd_io.etcd.server.v3.etcdserver.errors.ErrCorrupt _ _ (by simp [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.grpcErrKeyGlobals]) $$ Hc
    | noSpace =>
      simp only [apply.rejErrIs]
      iunfold txn.errVarIs at Hrj
      icases Hrj with ⟨%e, #Hc, %Hee⟩
      rw [Hee]
      iapply errMsgUnlisted_of_listed go_etcd_io.etcd.server.v3.etcdserver.errors.ErrNoSpace _ _ (by simp [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.grpcErrKeyGlobals]) $$ Hc
    | auth =>
      simp only [apply.rejErrIs]
      icases Hrj with ⟨%Hn, #Ha⟩
      iunfold authApplyErrIs at Ha
      icases Ha with ⟨-, #Ha⟩
      iapply errMsgUnlisted_of_errMsgP
      iapply errMsgP_mono _ kvMsgOk _ (fun _ h => h.1)
      iapply errMsgP_of_authErrVarIs _ Hn $$ Pa Ha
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
      simp only [apply.rejErrIs]
      iunfold txn.checkErrIsAt at Hrj
      icases Hrj with ⟨Hrj, -⟩
      iunfold txn.checkErrIs at Hrj
      icases Hrj with (Hrj | Hrj | ⟨%ef, #Hc, %Hee⟩ | ⟨%ec, #Hc, %Hee⟩)
      · iunfold txn.errVarIs at Hrj
        icases Hrj with ⟨%e, #Hc, %Hee⟩
        rw [Hee]
        iapply errMsgUnlisted_of_listed go_etcd_io.etcd.server.v3.lease.ErrLeaseNotFound _ _ (by simp [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.grpcErrKeyGlobals]) $$ Hc
      · iunfold txn.errVarIs at Hrj
        icases Hrj with ⟨%e, #Hc, %Hee⟩
        rw [Hee]
        iapply errMsgUnlisted_of_listed go_etcd_io.etcd.server.v3.etcdserver.errors.ErrKeyNotFound _ _ (by simp [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.grpcErrKeyGlobals]) $$ Hc
      · rw [Hee]
        iapply errMsgUnlisted_of_listed go_etcd_io.etcd.server.v3.storage.mvcc.ErrFutureRev _ _
          (by simp [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.grpcErrKeyGlobals]) $$ Hc
      · rw [Hee]
        iapply errMsgUnlisted_of_listed go_etcd_io.etcd.server.v3.storage.mvcc.ErrCompacted _ _
          (by simp [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.grpcErrKeyGlobals]) $$ Hc
  · simp only [apply.txnAnswerIs, apply.txnOutcomeIs, apply.noSpaceErrIs]
    icases Hpo with ⟨⟨-, Hns⟩, -⟩
    cases ns
    · simp only [Bool.false_eq_true, ↓reduceIte]
      icases Hns with %h
      exact absurd h hne
    · simp only [↓reduceIte]
      iunfold txn.errVarIs at Hns
      icases Hns with ⟨%e, #Hc, %Hee⟩
      rw [Hee]
      iapply errMsgUnlisted_of_listed go_etcd_io.etcd.server.v3.etcdserver.errors.ErrNoSpace _ _
        (by simp [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.grpcErrKeyGlobals]) $$ Hc

open Iris.ProofMode in
/-- **A writing transaction's error's `Error()`** (kvscw, #84): no KV refusal's description, unless
it is a key of the gRPC error map (`errMsgUnlisted_of_appliedErrTxn`, `errMsgP_of_propErrIs`); the
error outcome kept. -/
theorem txnErrOkM_unlisted (on : Bool) (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames)
    (tok : Option GoString) (F : mvcc.Log) (t : TxnModel) (Q : KVState → IProp GF)
    (err : GoInterface) (hne : err ≠ GoInterface.nil) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3 ⊢
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth -∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors -∗
      txnErrOkM on s E ρ tok F t Q err -∗
      txnErrOkM on s E ρ tok F t Q err ∗ errMsgUnlisted err (fun m => m ∉ go_etcd_io.etcd.cache.v3.kvRefusalDescs) := by
  iintro #Pr #Pa #Pe H
  ihave Hp := persistent_entails_left
    (P := iprop(isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3 ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors ∗
      txnErrOkM on s E ρ tok F t Q err))
    (Q := errMsgUnlisted err (fun m => m ∉ go_etcd_io.etcd.cache.v3.kvRefusalDescs))
    (by
      iintro ⟨#Pr, #Pa, #Pe, H⟩
      unfold txnErrOkM
      icases H with ⟨%tw, -, (⟨%hm, %rq', %Hw, Ha, -, -⟩ | ⟨#HpE, -⟩)⟩
      · subst Hw
        iapply errMsgUnlisted_of_appliedErrTxn E tw hm F err hne $$ Pa Ha
      · iapply errMsgUnlisted_of_errMsgP
        iapply errMsgP_mono _ kvMsgOk _ (fun _ h => h.1)
        iapply errMsgP_of_propErrIs _ hne $$ Pr Pa Pe HpE) $$ [H]
  · iframe Pr Pa Pe H
  icases Hp with ⟨⟨-, -, -, H⟩, #HU⟩
  iframe H HU

open Iris.ProofMode in
/-- **A read-only transaction's error's `Error()` is no KV refusal's description, unless it is a
map key** (kvscw, #84; `txnRoErrIs`): the auth package's (`auth: …`), the read index's (`context …`,
`etcdserver: …`), mvcc's two (keys of the map), `executeTxn`'s wrap (`applyTxn: failed Range: …`). -/
theorem errMsgUnlisted_of_txnRoErrIs (err : GoInterface) (hne : err ≠ GoInterface.nil) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ⊢
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors -∗
      txnRoErrIs err -∗
      errMsgUnlisted err (fun m => m ∉ go_etcd_io.etcd.cache.v3.kvRefusalDescs) := by
  iintro #Pa #Pe #H
  ihave #Hei : (go_etcd_io.etcd.server.v3.etcdserver.errors.errorsInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Pe
  icases Hei with ⟨-, #Hev, -⟩
  iunfold txnRoErrIs at H
  icases H with (#Hau | #Hrd | #Hc | #Hk)
  · iapply errMsgUnlisted_of_errMsgP
    iapply errMsgP_mono _ kvMsgOk _ (fun _ h => h.1)
    iapply errMsgP_of_authErrVarIs err hne $$ Pa Hau
  · iapply errMsgUnlisted_of_errMsgP
    iunfold readErrIs at Hrd
    icases Hrd with (%Hn | #Hc | #Hs | #Hl | #Ht)
    · exact absurd Hn hne
    · iapply errMsgP_of_isCtxErr _ (by unfold go_etcd_io.etcd.cache.v3.kvRefusalDescs go_etcd_io.etcd.cache.v3.keyNotFoundDesc go_etcd_io.etcd.cache.v3.dupKeyDesc go_etcd_io.etcd.cache.v3.tooManyOpsDesc; decide) $$ Hc
    · ihave #Hnv := EtcdGrove.errorsNewVars_mem
        (X := go_etcd_io.etcd.server.v3.etcdserver.errors.ErrStopped) (m := go!"etcdserver: server stopped")
        (by unfold go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs; mem_tac) $$ Hev
      iapply errMsgP_of_newVar _ _ _ (by unfold go_etcd_io.etcd.cache.v3.kvRefusalDescs go_etcd_io.etcd.cache.v3.keyNotFoundDesc go_etcd_io.etcd.cache.v3.dupKeyDesc go_etcd_io.etcd.cache.v3.tooManyOpsDesc; decide) $$ Hnv Hs
    · ihave #Hnv := EtcdGrove.errorsNewVars_mem
        (X := go_etcd_io.etcd.server.v3.etcdserver.errors.ErrLeaderChanged) (m := go!"etcdserver: leader changed")
        (by unfold go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs; mem_tac) $$ Hev
      iapply errMsgP_of_newVar _ _ _ (by unfold go_etcd_io.etcd.cache.v3.kvRefusalDescs go_etcd_io.etcd.cache.v3.keyNotFoundDesc go_etcd_io.etcd.cache.v3.dupKeyDesc go_etcd_io.etcd.cache.v3.tooManyOpsDesc; decide) $$ Hnv Hl
    · ihave #Hnv := EtcdGrove.errorsNewVars_mem
        (X := go_etcd_io.etcd.server.v3.etcdserver.errors.ErrTimeout) (m := go!"etcdserver: request timed out")
        (by unfold go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs; mem_tac) $$ Hev
      iapply errMsgP_of_newVar _ _ _ (by unfold go_etcd_io.etcd.cache.v3.kvRefusalDescs go_etcd_io.etcd.cache.v3.keyNotFoundDesc go_etcd_io.etcd.cache.v3.dupKeyDesc go_etcd_io.etcd.cache.v3.tooManyOpsDesc; decide) $$ Hnv Ht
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
    intro h
    exact (by unfold go_etcd_io.etcd.cache.v3.kvRefusalDescs go_etcd_io.etcd.cache.v3.keyNotFoundDesc go_etcd_io.etcd.cache.v3.dupKeyDesc go_etcd_io.etcd.cache.v3.tooManyOpsDesc; decide :
      ∀ d ∈ go_etcd_io.etcd.cache.v3.kvRefusalDescs, ¬ go!"applyTxn: failed Range: " <+: d) _ h ⟨s, rfl⟩

/-! ### Which error answers are protobuf's marshal errors (kvscw P4, #84)

`srvKVAnsM.passL` (put, writing txn): `proto.marshalErrIs e`. Every other source of a put's or a
writing transaction's error is an `errors.New` variable (an `*errorString`, by its message cell) or a
context error (`*errorString` or `deadlineExceededError{}`): no marshal error, by type. -/

/-- An `*errorString` is no protobuf marshal error. -/
theorem not_marshalErrIs_errStr (x : Loc) :
    ¬ proto.marshalErrIs (interface.mkOk (go.GoType.PointerType _root_.Perennial.errors.errorString.ty) #x) := by
  rintro (h | ⟨t, l, h, ht⟩)
  · injection h with h; injection h with h
    unfold google_golang_org.protobuf.internal.impl.errInvalidUTF8.ty at h; cases h
  · injection h with h; injection h with h
    injection h with h; exact ht h.symm

/-- `context.DeadlineExceeded`'s value is no protobuf marshal error. -/
theorem not_marshalErrIs_de :
    ¬ proto.marshalErrIs (interface.mkOk _root_.Perennial.context.deadlineExceededError.ty
      #(zero_val _root_.Perennial.context.deadlineExceededError)) := by
  rintro (h | ⟨t, l, h, -⟩)
  · injection h with h; injection h with h
    unfold google_golang_org.protobuf.internal.impl.errInvalidUTF8.ty
      _root_.Perennial.context.deadlineExceededError.ty at h
    injection h with h
    exact absurd h (by decide)
  · injection h with h; injection h with h
    unfold _root_.Perennial.context.deadlineExceededError.ty at h; cases h

theorem not_marshalErrIs_nil : ¬ proto.marshalErrIs GoInterface.nil := by
  rintro (h | ⟨t, l, h, -⟩) <;> cases h

open Iris.ProofMode in
/-- An `errors.New` variable's error (with its message cell) is no marshal error. -/
theorem notMarshal_of_cell (X m : GoString) (e : GoInterface) :
    EtcdGrove.errVarCell (GF := GF) X m ⊢ (globalAddr X ↦□ e : IProp GF) -∗
      ⌜¬ proto.marshalErrIs e⌝ := by
  iintro #C #He
  iunfold EtcdGrove.errVarCell at C
  icases C with ⟨%x, #Hx, -⟩
  icombine He Hx gives %h
  subst h
  ipureintro; exact not_marshalErrIs_errStr x

open Iris.ProofMode in
theorem notMarshal_of_isCtxErr (e : GoInterface) :
    context.isCtxErr (GF := GF) e ⊢ ⌜¬ proto.marshalErrIs e⌝ := by
  iintro #He
  iunfold context.isCtxErr at He
  icases He with (⟨-, %x, %hx, -⟩ | ⟨-, %hv⟩)
  · subst hx; ipureintro; exact not_marshalErrIs_errStr x
  · subst hv; ipureintro; exact not_marshalErrIs_de

open Iris.ProofMode in
theorem notMarshal_of_errorsVar (X m : GoString)
    (hm : (X, m) ∈ go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs) (e : GoInterface) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors ⊢
      (globalAddr X ↦□ e : IProp GF) -∗ ⌜¬ proto.marshalErrIs e⌝ := by
  iintro #Pe #He
  ihave #Hei : (go_etcd_io.etcd.server.v3.etcdserver.errors.errorsInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Pe
  icases Hei with ⟨-, -, #Hcells⟩
  ihave #CX := EtcdGrove.errVarCells_mem hm $$ Hcells
  iapply notMarshal_of_cell $$ CX He

open Iris.ProofMode in
theorem notMarshal_of_authErrVarIs (e : GoInterface) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ⊢
      authErrVarIs e -∗ ⌜¬ proto.marshalErrIs e⌝ := by
  iintro #Pa #Hau
  iunfold authErrVarIs at Hau
  icases Hau with (%Hn | ⟨%g, %ea, %Hg, #Hge, %He⟩)
  · subst Hn; ipureintro; exact not_marshalErrIs_nil
  subst He
  obtain ⟨⟨g', m⟩, hmem, rfl⟩ := List.mem_map.1 (authErrVarNames_sub Hg.1)
  ihave #Ha : (go_etcd_io.etcd.server.v3.auth.authInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Pa
  icases Ha with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, #HAC, -⟩
  ihave #Hcell := EtcdGrove.errVarCells_mem hmem $$ HAC
  iapply notMarshal_of_cell $$ Hcell Hge

open Iris.ProofMode in
theorem notMarshal_of_leaseNotFound (e : GoInterface) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.lease ⊢
      (globalAddr go_etcd_io.etcd.server.v3.lease.ErrLeaseNotFound ↦□ e : IProp GF) -∗
      ⌜¬ proto.marshalErrIs e⌝ := by
  iintro #Pl #He
  ihave Hli : (go_etcd_io.etcd.server.v3.lease.leaseInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Pl
  icases Hli with ⟨-, -, -, -, -, -, -, #CNF, -⟩
  iapply notMarshal_of_cell $$ CNF He

open Iris.ProofMode in
theorem notMarshal_of_mvccReadErr (e : GoInterface) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc ⊢
      ((globalAddr go_etcd_io.etcd.server.v3.storage.mvcc.ErrFutureRev ↦□ e : IProp GF) ∨
        (globalAddr go_etcd_io.etcd.server.v3.storage.mvcc.ErrCompacted ↦□ e : IProp GF)) -∗
      ⌜¬ proto.marshalErrIs e⌝ := by
  iintro #Pm #He
  ihave #Hm : (go_etcd_io.etcd.server.v3.storage.mvcc.mvccInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Pm
  icases Hm with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, #CC, #CF, -⟩
  icases He with (#He | #He)
  · iapply notMarshal_of_cell $$ CF He
  · iapply notMarshal_of_cell $$ CC He

open Iris.ProofMode in
/-- **A proposal's failure is a marshal error only with `notCtxTree`** (`srvKVAnsM.passL`'s hint):
`propErrIs`' marshal disjunct carries it, the others are no marshal errors. -/
theorem marshalHint_of_propErrIs (e : GoInterface) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3 ⊢
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth -∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors -∗
      propErrIs e -∗ □ (⌜proto.marshalErrIs e⌝ -∗ notCtxTree e) := by
  iintro #Pr #Pa #Pe #H
  iunfold propErrIs at H
  icases H with (#Hn | #Hau | ⟨-, -, #Hnc⟩ | ⟨%X, %HX, #HXe⟩)
  · iunfold raftPropErrIs at Hn
    icases Hn with (%Hn | #Hs | #Hd | #Hc)
    · subst Hn; iintro !> %hM; exact absurd hM not_marshalErrIs_nil
    · ihave ⟨#CS, -⟩ := raftPropErrCells $$ Pr
      ihave %h := notMarshal_of_cell _ _ _ $$ CS Hs
      iintro !> %hM; exact absurd hM h
    · ihave ⟨-, #CD⟩ := raftPropErrCells $$ Pr
      ihave %h := notMarshal_of_cell _ _ _ $$ CD Hd
      iintro !> %hM; exact absurd hM h
    · ihave %h := notMarshal_of_isCtxErr _ $$ Hc
      iintro !> %hM; exact absurd hM h
  · ihave %h := notMarshal_of_authErrVarIs _ $$ Pa Hau
    iintro !> %hM; exact absurd hM h
  · iintro !> -; iexact Hnc
  · obtain ⟨m, hm, -, -⟩ := propErrVars_msg X HX
    ihave %h := notMarshal_of_errorsVar _ _ hm _ $$ Pe HXe
    iintro !> %hM; exact absurd hM h

open Iris.ProofMode in
/-- **A put's apply error is no marshal error**: an `errors.New` variable (`etcdserver/errors`', the
lessor's, the auth package's). -/
theorem notMarshal_of_appliedErrPut (E : apply.AEnv GF) (op : OpFull) (hm : apply.HeaderModel)
    (F : mvcc.Log) (err : GoInterface) (hne : err ≠ GoInterface.nil) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ⊢
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors -∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.lease -∗
      appliedErr E (apply.withHeader (irrPut op) hm) F err -∗ ⌜¬ proto.marshalErrIs err⌝ := by
  iintro #Pa #Pe #Pl H
  have Hk : apply.dispatchKind (apply.withHeader (irrPut op) hm) = .put := by
    rw [dispatchKind_withHeader, irrPut_kind]
  iunfold appliedErr at H
  icases H with ⟨%ar, %v, #Hv, %He, Hr⟩
  iunfold resultIs at Hr
  icases Hr with ⟨%Hnn, %y, %y', %out, %Hs, %Hao, Hres, -⟩
  have Hstep := Hs.1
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
  rw [He]
  rcases o with k | ⟨l, ns⟩
  · simp only [apply.putAnswerIs, apply.putOutcomeIs]
    icases Hpo with ⟨-, Hrj⟩
    cases k with
    | corrupt =>
      simp only [apply.rejErrIs]
      iunfold txn.errVarIs at Hrj
      icases Hrj with ⟨%e, #Hc, %Hee⟩
      rw [Hee]
      iapply notMarshal_of_errorsVar _ _ (by unfold go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs; mem_tac) _ $$ Pe Hc
    | noSpace =>
      simp only [apply.rejErrIs]
      iunfold txn.errVarIs at Hrj
      icases Hrj with ⟨%e, #Hc, %Hee⟩
      rw [Hee]
      iapply notMarshal_of_errorsVar _ _ (by unfold go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs; mem_tac) _ $$ Pe Hc
    | auth =>
      simp only [apply.rejErrIs]
      icases Hrj with ⟨%Hn, #Ha⟩
      iunfold authApplyErrIs at Ha
      icases Ha with ⟨-, #Ha⟩
      iapply notMarshal_of_authErrVarIs $$ Pa Ha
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
      simp only [apply.rejErrIs]
      icases Hrj with (Hrj | Hrj)
      · iunfold txn.errVarIs at Hrj
        icases Hrj with ⟨%e, #Hc, %Hee⟩
        rw [Hee]
        iapply notMarshal_of_leaseNotFound $$ Pl Hc
      · iunfold txn.errVarIs at Hrj
        icases Hrj with ⟨%e, #Hc, %Hee⟩
        rw [Hee]
        iapply notMarshal_of_errorsVar _ _ (by unfold go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs; mem_tac) _ $$ Pe Hc
  · simp only [apply.putAnswerIs, apply.putOutcomeIs, apply.noSpaceErrIs]
    icases Hpo with ⟨⟨-, Hns⟩, -⟩
    cases ns
    · simp only [Bool.false_eq_true, ↓reduceIte]
      icases Hns with %h
      exact absurd h hne
    · simp only [↓reduceIte]
      iunfold txn.errVarIs at Hns
      icases Hns with ⟨%e, #Hc, %Hee⟩
      rw [Hee]
      iapply notMarshal_of_errorsVar _ _ (by unfold go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs; mem_tac) _ $$ Pe Hc

open Iris.ProofMode in
/-- **A transaction's apply error is no marshal error** (`notMarshal_of_appliedErrPut`'s; with
`checkTxn`'s mvcc errors). -/
theorem notMarshal_of_appliedErrTxn (E : apply.AEnv GF) (tw : txn.TxnModelW)
    (hm : apply.HeaderModel) (F : mvcc.Log) (err : GoInterface) (hne : err ≠ GoInterface.nil) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ⊢
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors -∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.lease -∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc -∗
      appliedErr E (apply.withHeader (irrTxn tw) hm) F err -∗ ⌜¬ proto.marshalErrIs err⌝ := by
  iintro #Pa #Pe #Pl #Pm H
  have Hk : apply.dispatchKind (apply.withHeader (irrTxn tw) hm) = .txn := by
    rw [dispatchKind_withHeader, irrTxn_kind]
  iunfold appliedErr at H
  icases H with ⟨%ar, %v, #Hv, %He, Hr⟩
  iunfold resultIs at Hr
  icases Hr with ⟨%Hnn, %y, %y', %out, %Hs, %Hao, Hres, -⟩
  have Hstep := Hs.1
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
  icases Hans with ⟨%op', %r, %Hop, Hpo⟩
  rw [He]
  rcases o with k | ⟨l, ns⟩
  · simp only [apply.txnAnswerIs, apply.txnOutcomeIs]
    icases Hpo with ⟨-, Hrj⟩
    cases k with
    | corrupt =>
      simp only [apply.rejErrIs]
      iunfold txn.errVarIs at Hrj
      icases Hrj with ⟨%e, #Hc, %Hee⟩
      rw [Hee]
      iapply notMarshal_of_errorsVar _ _ (by unfold go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs; mem_tac) _ $$ Pe Hc
    | noSpace =>
      simp only [apply.rejErrIs]
      iunfold txn.errVarIs at Hrj
      icases Hrj with ⟨%e, #Hc, %Hee⟩
      rw [Hee]
      iapply notMarshal_of_errorsVar _ _ (by unfold go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs; mem_tac) _ $$ Pe Hc
    | auth =>
      simp only [apply.rejErrIs]
      icases Hrj with ⟨%Hn, #Ha⟩
      iunfold authApplyErrIs at Ha
      icases Ha with ⟨-, #Ha⟩
      iapply notMarshal_of_authErrVarIs $$ Pa Ha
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
      simp only [apply.rejErrIs]
      iunfold txn.checkErrIsAt at Hrj
      icases Hrj with ⟨Hrj, -⟩
      iunfold txn.checkErrIs at Hrj
      icases Hrj with (Hrj | Hrj | ⟨%ef, #Hc, %Hee⟩ | ⟨%ec, #Hc, %Hee⟩)
      · iunfold txn.errVarIs at Hrj
        icases Hrj with ⟨%e, #Hc, %Hee⟩
        rw [Hee]
        iapply notMarshal_of_leaseNotFound $$ Pl Hc
      · iunfold txn.errVarIs at Hrj
        icases Hrj with ⟨%e, #Hc, %Hee⟩
        rw [Hee]
        iapply notMarshal_of_errorsVar _ _ (by unfold go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs; mem_tac) _ $$ Pe Hc
      · rw [Hee]
        iapply notMarshal_of_mvccReadErr $$ Pm; ileft; iexact Hc
      · rw [Hee]
        iapply notMarshal_of_mvccReadErr $$ Pm; iright; iexact Hc
  · simp only [apply.txnAnswerIs, apply.txnOutcomeIs, apply.noSpaceErrIs]
    icases Hpo with ⟨⟨-, Hns⟩, -⟩
    cases ns
    · simp only [Bool.false_eq_true, ↓reduceIte]
      icases Hns with %h
      exact absurd h hne
    · simp only [↓reduceIte]
      iunfold txn.errVarIs at Hns
      icases Hns with ⟨%e, #Hc, %Hee⟩
      rw [Hee]
      iapply notMarshal_of_errorsVar _ _ (by unfold go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs; mem_tac) _ $$ Pe Hc

open Iris.ProofMode in
/-- **A writing transaction's error is a marshal error only with `notCtxTree`** (`srvKVAnsM.passL`'s
hint; the error outcome kept). -/
theorem txnErrOkM_hint (on : Bool) (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames)
    (tok : Option GoString) (F : mvcc.Log) (t : TxnModel) (Q : KVState → IProp GF)
    (err : GoInterface) (hne : err ≠ GoInterface.nil) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3 ⊢
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth -∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors -∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.lease -∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc -∗
      txnErrOkM on s E ρ tok F t Q err -∗
      txnErrOkM on s E ρ tok F t Q err ∗ □ (⌜proto.marshalErrIs err⌝ -∗ notCtxTree err) := by
  iintro #Pr #Pa #Pe #Pl #Pm H
  ihave Hp := persistent_entails_left
    (P := iprop(isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3 ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.lease ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc ∗
      txnErrOkM on s E ρ tok F t Q err))
    (Q := iprop(□ (⌜proto.marshalErrIs err⌝ -∗ notCtxTree err)))
    (by
      iintro ⟨#Pr, #Pa, #Pe, #Pl, #Pm, H⟩
      unfold txnErrOkM
      icases H with ⟨%tw, -, (⟨%hm, %rq', %Hw, Ha, -, -⟩ | ⟨#HpE, -⟩)⟩
      · subst Hw
        ihave %h := notMarshal_of_appliedErrTxn E tw hm F err hne $$ Pa Pe Pl Pm Ha
        iintro !> %hM; exact absurd hM h
      · iapply marshalHint_of_propErrIs $$ Pr Pa Pe HpE) $$ [H]
  · iframe Pr Pa Pe Pl Pm H
  icases Hp with ⟨⟨-, -, -, -, -, H⟩, #HU⟩
  iframe H HU

/-- **A map entry's description is no KV refusal's** (kvscw, #84): the map's facts on it
(`grpcErrMapOk_valKV`/`_keyKV`), at a key other than `errors.ErrKeyNotFound`'s. -/
theorem notKvRefusal_of_map (k kn : GoInterface) (m : GoString) (hk : k ≠ kn)
    (h : m ≠ go_etcd_io.etcd.cache.v3.dupKeyDesc ∧ m ≠ go_etcd_io.etcd.cache.v3.tooManyOpsDesc) :
    (⌜m = go_etcd_io.etcd.cache.v3.keyNotFoundDesc⌝ → (globalAddr go_etcd_io.etcd.server.v3.etcdserver.errors.ErrKeyNotFound ↦□ k : IProp GF)) ⊢
      (globalAddr go_etcd_io.etcd.server.v3.etcdserver.errors.ErrKeyNotFound ↦□ kn : IProp GF) -∗
      ⌜m ∉ go_etcd_io.etcd.cache.v3.kvRefusalDescs⌝ := by
  iintro #G #Hkn
  by_cases hm : m = go_etcd_io.etcd.cache.v3.keyNotFoundDesc
  · ihave #Hk := G $$ %hm
    icombine Hk Hkn gives %e
    exact absurd e hk
  · ipureintro
    simp only [go_etcd_io.etcd.cache.v3.kvRefusalDescs, List.mem_cons, List.not_mem_nil, or_false]
    rintro (h' | h' | h')
    · exact hm h'
    · exact h.1 h'
    · exact h.2 h'

/-- **A map entry's description is neither a KV refusal's nor `authNotEnabledDesc`** (#84 part 2 F1):
`notKvRefusal_of_map`'s, with the entry's `authNotEnabledDesc` fact. -/
theorem notKvAuthn_of_map (k kn : GoInterface) (m : GoString) (hk : k ≠ kn)
    (hA : m ≠ go_etcd_io.etcd.cache.v3.authNotEnabledDesc)
    (h : m ≠ go_etcd_io.etcd.cache.v3.dupKeyDesc ∧ m ≠ go_etcd_io.etcd.cache.v3.tooManyOpsDesc) :
    (⌜m = go_etcd_io.etcd.cache.v3.keyNotFoundDesc⌝ → (globalAddr go_etcd_io.etcd.server.v3.etcdserver.errors.ErrKeyNotFound ↦□ k : IProp GF)) ⊢
      (globalAddr go_etcd_io.etcd.server.v3.etcdserver.errors.ErrKeyNotFound ↦□ kn : IProp GF) -∗
      ⌜m ∉ go_etcd_io.etcd.cache.v3.kvRefusalDescs ∧ m ≠ go_etcd_io.etcd.cache.v3.authNotEnabledDesc⌝ := by
  iintro #G #Hkn
  ihave %h1 := notKvRefusal_of_map k kn m hk h $$ G Hkn
  ipureintro; exact ⟨h1, hA⟩

open Iris.ProofMode in
/-- **mvcc's two read errors are not `auth.ErrAuthNotEnabled`** (#84 part 2 F1): their message cells
differ. -/
theorem mvccReadErrs_ne_authNotEnabled (kf kc ka : GoInterface) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc ⊢
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth -∗
      (globalAddr go_etcd_io.etcd.server.v3.storage.mvcc.ErrFutureRev ↦□ kf : IProp GF) -∗
      (globalAddr go_etcd_io.etcd.server.v3.storage.mvcc.ErrCompacted ↦□ kc : IProp GF) -∗
      (globalAddr go_etcd_io.etcd.server.v3.auth.ErrAuthNotEnabled ↦□ ka : IProp GF) -∗ ⌜kf ≠ ka ∧ kc ≠ ka⌝ := by
  iintro #Pm #Pa #Hkf #Hkc #Hka
  ihave #HaI : (go_etcd_io.etcd.server.v3.auth.authInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Pa
  icases HaI with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, #HAC0, -⟩
  ihave #CK := EtcdGrove.errVarCells_mem (l := go_etcd_io.etcd.server.v3.auth.authErrMsgs)
    (X := go_etcd_io.etcd.server.v3.auth.ErrAuthNotEnabled) (m := go!"auth: authentication is not enabled")
    (by unfold go_etcd_io.etcd.server.v3.auth.authErrMsgs; mem_tac) $$ HAC0
  ihave #Hm : (go_etcd_io.etcd.server.v3.storage.mvcc.mvccInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Pm
  icases Hm with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, #CC, #CF, -⟩
  ihave %h1 := errVarCell_val_ne _ _ _ _ (by decide) kf ka $$ CF CK Hkf Hka
  ihave %h2 := errVarCell_val_ne _ _ _ _ (by decide) kc ka $$ CC CK Hkc Hka
  ipureintro; exact ⟨h1, h2⟩

open Iris.ProofMode in
theorem passSrcIs_of_cell (X m : GoString) (e : GoInterface) :
    EtcdGrove.errVarCell (GF := GF) X m ⊢ (globalAddr X ↦□ e : IProp GF) -∗ passSrcIs e := by
  iintro #C #He
  iunfold EtcdGrove.errVarCell at C
  icases C with ⟨%x, #Hx, -⟩
  icombine He Hx gives %h
  subst h
  iunfold passSrcIs
  iright; ileft; ipureintro; exact ⟨x, rfl⟩

open Iris.ProofMode in
theorem ctxDescP_of_descs :
    go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.ctxErrDescs (GF := GF) ⊢ ctxDescP rangeErrMsgOk := by
  iintro #Hcd
  iunfold go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.ctxErrDescs at Hcd
  icases Hcd with ⟨⟨%ecn, #Hcn, %mcn, #Dcn, %Hdcn⟩, ⟨%ede, #Hde, %mde, #Dde, %Hdde⟩⟩
  iunfold ctxDescP
  iintro !> %x (#Hx | #Hx)
  · icombine Hx Hcn gives %h; subst h; iexists mcn; iframe Dcn; ipureintro; exact Hdcn
  · icombine Hx Hde gives %h; subst h; iexists mde; iframe Dde; ipureintro; exact Hdde

open Iris.ProofMode in
/-- **An error passed through by `togRPCError`** (`ctxPassed`) that is no marshal error, of
`passSrcIs`, has a context error's description, so one of any `P` the context's two have (`ctxDescP`). -/
theorem passedDesc (P : GoString → Prop) (e : GoInterface) (hne : e ≠ GoInterface.nil) :
    passSrcIs (GF := GF) e ⊢ ⌜¬ proto.marshalErrIs e⌝ -∗ ctxDescP P -∗ ctxPassed e -∗
      ∃ m : GoString, go_etcd_io.etcd.cache.v3.descIs e m ∗ ⌜P m⌝ := by
  iintro #Hs %hM #Hcx #Hp
  iunfold ctxDescP at Hcx
  iunfold passSrcIs at Hs
  icases Hs with (%Hn | %Hx | #Hc | %Hm)
  · exact absurd Hn hne
  · obtain ⟨x, rfl⟩ := Hx
    iunfold ctxPassed at Hp
    have hl := EtcdGrove.errorString_errLeaf x
    ihave #Hx' := Hp $$ %(⟨go.GoType.PointerType _root_.Perennial.errors.errorString.ty, #x⟩ : GoInterfaceOk)
      %(And.intro rfl ⟨hl.2.1, hl.2.2.1⟩)
    iapply Hcx $$ Hx'
  · iunfold context.isCtxErr at Hc
    icases Hc with (⟨#HcV, -⟩ | ⟨#HdV, -⟩)
    · iapply Hcx $$ [HcV]; ileft; iexact HcV
    · iapply Hcx $$ [HdV]; iright; iexact HdV
  · exact absurd Hm hM

/-- **A value of the gRPC error map, all its facts of one description** (`grpcErrMapAuthOk`; error reasons,
2026-12-22): `grpcErrMapAuthOk_valKV`'s, with the description's reading as an auth error (`permDescOf`). -/
theorem grpcErrMapAuthOk_valAll {M : GMap GoInterface GoInterface} {kf kc ka k v : GoInterface}
    (hne : k ≠ GoInterface.nil) :
    go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.grpcErrMapAuthOk (GF := GF) M kf kc ka ⊢ ⌜M !! k = some v⌝ -∗
      ∃ mv : GoString, go_etcd_io.etcd.cache.v3.descIs v mv ∗
        ⌜(mv = go_etcd_io.etcd.cache.v3.futureRevDesc → k = kf) ∧ (mv = go_etcd_io.etcd.cache.v3.compactedDesc → k = kc) ∧
          (mv = go_etcd_io.etcd.cache.v3.authNotEnabledDesc → k = ka)⌝ ∗
        ⌜mv ≠ go_etcd_io.etcd.cache.v3.dupKeyDesc ∧ mv ≠ go_etcd_io.etcd.cache.v3.tooManyOpsDesc⌝ ∗
        (⌜mv = go_etcd_io.etcd.cache.v3.keyNotFoundDesc⌝ → globalAddr go_etcd_io.etcd.server.v3.etcdserver.errors.ErrKeyNotFound ↦□ k) ∗
        permDescOf k mv := by
  unfold go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.grpcErrMapAuthOk
  iintro #H %hk
  ihave ⟨H1, -⟩ := H $$ %k %v %hk
  icases H1 with ⟨%mv, #D, %a, %b, #c, #d, #e⟩
  iexists mv
  iframe D c
  isplitl []
  · ipureintro; exact a
  isplitl []
  · ipureintro; exact b
  iapply permDescOf_of_key k mv hne $$ d e

theorem rangeKeys_msgOk (s : GoString) : rangeMsgOk (go!"rangeKeys: " ++ s) :=
  rangeMsgOk_of_prefix _ _
    (by unfold go_etcd_io.etcd.cache.v3.futureRevDesc; decide)
    (by unfold go_etcd_io.etcd.cache.v3.compactedDesc; decide)
    (by unfold go_etcd_io.etcd.cache.v3.kvRefusalDescs go_etcd_io.etcd.cache.v3.keyNotFoundDesc go_etcd_io.etcd.cache.v3.dupKeyDesc go_etcd_io.etcd.cache.v3.tooManyOpsDesc; decide)
    (by unfold go_etcd_io.etcd.cache.v3.authNotEnabledDesc; decide)
    (by unfold authnNeverDescs; decide)

open Iris.ProofMode in
/-- **S4: what `togRPCError` made of a `Range` error** (k8s etcd3 7c-2 part 2): the gRPC error has
the future revision's description only if `Range`'s was mvcc's `ErrFutureRev`, with the read's facts
(`rangeErrAt`), likewise the compacted one's (`rangeErrDesc`). By `togRPCError`'s branch
(`grpcErrOut`): passed through, a context error's description (`passedDesc`, `rangeErrOther_facts`); mapped, the map's value, of a read
error's description only at mvcc's matching error (`grpcErrMapOk`); the fallback, of a description
that is neither (`rangeErrMsgOk`, the `Error()` of `Range`'s errors, `errMsgP_of_rangeErrOut`). -/
theorem rangeErrDesc_of_grpcErrOut [_root_.Perennial.context.Assumptions] (E : apply.AEnv GF) (γr : ReadNames) (c : w64)
    (F : mvcc.Log) (o : OpFull) (Q : List EntryModel → IProp GF) (e err : GoInterface)
    (hne : e ≠ GoInterface.nil) :
    isPkgInit (PROP := IProp GF) pkg_id.context ⊢
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc -∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth -∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors -∗
      rangeErrOut E γr c F o Q e -∗ grpcErrOut rangeMsgOk e err -∗
      rangeErrDesc E γr c F o Q (permDescOf e) err := by
  iintro #Pc #Pm #Pa #Pe #H #G
  ihave #Hcd := ctxDescP_of_init rangeMsgOk (by unfold rangeMsgOk rangeErrMsgOk; decide) $$ Pc
  iunfold grpcErrOut at G
  icases G with ⟨%mp, %M, %kf, %kc, %ka, -, -, #Hkf, #Hkc, #HM, #Hka, #HMA, #Hbr⟩
  -- mvcc's two errors differ (their message cells)
  ihave #Hcs : iprop(EtcdGrove.errVarCell go_etcd_io.etcd.server.v3.storage.mvcc.ErrFutureRev
      go!"mvcc: required revision is a future revision" ∗
      EtcdGrove.errVarCell go_etcd_io.etcd.server.v3.storage.mvcc.ErrCompacted
      go!"mvcc: required revision has been compacted") $$ []
  · ihave #Hm : (go_etcd_io.etcd.server.v3.storage.mvcc.mvccInit : IProp GF) $$ []
    · iapply isPkgInit_access $$ Pm
    icases Hm with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
      -, -, -, -, #CC, #CF, -⟩
    iframe CF CC
  icases Hcs with ⟨#CF0, #CC0⟩
  ihave %hkfc : ⌜kf ≠ kc⌝ $$ []
  · ihave #CF := CF0
    ihave #CC := CC0
    iunfold EtcdGrove.errVarCell at CF CC
    icases CF with ⟨%xf, #HF, #CFc⟩
    icases CC with ⟨%xc, #HC, #CCc⟩
    icombine Hkf HF gives %h1
    icombine Hkc HC gives %h2
    subst h1 h2
    ihave %Hne := EtcdGrove.errStrCell_ne xf xc _ _ (by decide) $$ CFc CCc
    ipureintro
    intro h; apply Hne; simp only [interface.mkOk] at h; injection h with h; injection h with _ hv
    exact go.intoVal_inj (V := Loc) hv
  -- (kvscw, #84) `errors.ErrKeyNotFound`, apart from mvcc's two
  ihave #CKc := errKeyNotFound_cell $$ Pe
  ihave #Hnk := errorsNewVar_of_errVarCell _ _ $$ CKc
  iunfold EtcdGrove.errorsNewVar at Hnk
  icases Hnk with ⟨%xk, #Hkn, -⟩
  ihave %Hkn0 := mvccReadErrs_ne_keyNotFound kf kc _ $$ Pm Pe Hkf Hkc Hkn
  ihave %Hka0 := mvccReadErrs_ne_authNotEnabled kf kc ka $$ Pm Pa Hkf Hkc Hka
  iunfold rangeErrDesc
  iunfold rangeErrOut at H
  icases H with (⟨%ef, #Hf, %He, #Hat⟩ | ⟨%ec, #Hc, %He, #Hat⟩ | #Hoth)
  · -- mvcc's `ErrFutureRev`
    icombine Hkf Hf gives %h
    subst He h
    icases Hbr with (⟨%Hee, #Hcp, -⟩ | %Hmap | ⟨-, %mfb, #Dfb, %Hfb⟩)
    · -- passed through: an `errors.New` variable's, so a context error's description
      subst Hee
      ihave #Hs := passSrcIs_of_cell _ _ _ $$ CF0 Hf
      ihave %hM := notMarshal_of_cell _ _ _ $$ CF0 Hf
      ihave ⟨%md, #Dd, %Hd⟩ := passedDesc rangeMsgOk _ hne $$ Hs %hM Hcd Hcp
      iexists md
      iframe Dd
      isplitl []
      · iright; iexact Hat
      isplitl []
      · ileft; ipureintro; exact Hd.1.2.1
      isplitl []
      · ipureintro; exact Hd.1.2.2
      iapply permDescOf_other _ _ Hd.2
    · ihave ⟨%mv, #Dv, %Hv, %Hv2, #Gv, #Wv⟩ := grpcErrMapAuthOk_valAll hne $$ HMA %Hmap
      iexists mv
      iframe Dv
      isplitl []
      · iright; iexact Hat
      isplitl []
      · ileft; ipureintro; intro hd; exact hkfc (Hv.2.1 hd)
      isplitl []
      · iapply notKvAuthn_of_map _ _ mv Hkn0.1 (fun hd => Hka0.1 (Hv.2.2 hd)) Hv2 $$ Gv Hkn
      · iexact Wv
    · iexists mfb
      iframe Dfb
      isplitl []
      · iright; iexact Hat
      isplitl []
      · ileft; ipureintro; exact Hfb.1.2.1
      isplitl []
      · ipureintro; exact Hfb.1.2.2
      · iapply permDescOf_other _ _ Hfb.2
  · -- mvcc's `ErrCompacted`
    icombine Hkc Hc gives %h
    subst He h
    icases Hbr with (⟨%Hee, #Hcp, -⟩ | %Hmap | ⟨-, %mfb, #Dfb, %Hfb⟩)
    · -- passed through: an `errors.New` variable's, so a context error's description
      subst Hee
      ihave #Hs := passSrcIs_of_cell _ _ _ $$ CC0 Hc
      ihave %hM := notMarshal_of_cell _ _ _ $$ CC0 Hc
      ihave ⟨%md, #Dd, %Hd⟩ := passedDesc rangeMsgOk _ hne $$ Hs %hM Hcd Hcp
      iexists md
      iframe Dd
      isplitl []
      · ileft; ipureintro; exact Hd.1.1
      isplitl []
      · iright; iexact Hat
      isplitl []
      · ipureintro; exact Hd.1.2.2
      iapply permDescOf_other _ _ Hd.2
    · ihave ⟨%mv, #Dv, %Hv, %Hv2, #Gv, #Wv⟩ := grpcErrMapAuthOk_valAll hne $$ HMA %Hmap
      iexists mv
      iframe Dv
      isplitl []
      · ileft; ipureintro; intro hd; exact hkfc (Hv.1 hd).symm
      isplitl []
      · iright; iexact Hat
      isplitl []
      · iapply notKvAuthn_of_map _ _ mv Hkn0.2 (fun hd => Hka0.2 (Hv.2.2 hd)) Hv2 $$ Gv Hkn
      · iexact Wv
    · iexists mfb
      iframe Dfb
      isplitl []
      · ileft; ipureintro; exact Hfb.1.1
      isplitl []
      · iright; iexact Hat
      isplitl []
      · ipureintro; exact Hfb.1.2.2
      · iapply permDescOf_other _ _ Hfb.2
  · -- the others
    ihave ⟨%Hap, #Hpt⟩ := rangeErrOther_facts rangeMsgOk rangeKeys_msgOk e kf kc hne $$ Pm Pa Pe Hcd Hkf Hkc Hoth
    ihave %Hekn := rangeErrOther_ne_keyNotFound e _ hne $$ Pa Pe Hkn Hoth
    ihave %Heka := rangeErrOther_ne_authNotEnabled e _ hne $$ Pa Pe Hka Hoth
    icases Hbr with (⟨%Hee, #Hcp, -⟩ | %Hmap | ⟨-, %mfb, #Dfb, %Hfb⟩)
    · ihave ⟨%md, #Dd, %Hd⟩ := Hpt $$ Hcp
      subst Hee
      iexists md
      iframe Dd
      isplitl []
      · ileft; ipureintro; exact Hd.1.1
      isplitl []
      · ileft; ipureintro; exact Hd.1.2.1
      isplitl []
      · ipureintro; exact Hd.1.2.2
      · iapply permDescOf_other _ _ Hd.2
    · ihave ⟨%mv, #Dv, %Hv, %Hv2, #Gv, #Wv⟩ := grpcErrMapAuthOk_valAll hne $$ HMA %Hmap
      iexists mv
      iframe Dv
      isplitl []
      · ileft; ipureintro; intro hd; exact Hap.1 (Hv.1 hd)
      isplitl []
      · ileft; ipureintro; intro hd; exact Hap.2 (Hv.2.1 hd)
      isplitl []
      · iapply notKvAuthn_of_map _ _ mv Hekn (fun hd => Heka (Hv.2.2 hd)) Hv2 $$ Gv Hkn
      · iexact Wv
    · iexists mfb
      iframe Dfb
      isplitl []
      · ileft; ipureintro; exact Hfb.1.1
      isplitl []
      · ileft; ipureintro; exact Hfb.1.2.1
      isplitl []
      · ipureintro; exact Hfb.1.2.2
      · iapply permDescOf_other _ _ Hfb.2

/-! ### Which errors `togRPCError` may pass through (kvscw P4, #84) -/

open Iris.ProofMode in
theorem passSrcIs_of_errorsVar (X m : GoString)
    (hm : (X, m) ∈ go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs) (e : GoInterface) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors ⊢
      (globalAddr X ↦□ e : IProp GF) -∗ passSrcIs e := by
  iintro #Pe #He
  ihave #Hei : (go_etcd_io.etcd.server.v3.etcdserver.errors.errorsInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Pe
  icases Hei with ⟨-, -, #Hcells⟩
  ihave #CX := EtcdGrove.errVarCells_mem hm $$ Hcells
  iapply passSrcIs_of_cell $$ CX He

open Iris.ProofMode in
theorem passSrcIs_of_authErrVarIs (e : GoInterface) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ⊢
      authErrVarIs e -∗ passSrcIs e := by
  iintro #Pa #Hau
  iunfold authErrVarIs at Hau
  icases Hau with (%Hn | ⟨%g, %ea, %Hg, #Hge, %He⟩)
  · iunfold passSrcIs; ileft; ipureintro; exact Hn
  subst He
  obtain ⟨⟨g', m⟩, hmem, rfl⟩ := List.mem_map.1 (authErrVarNames_sub Hg.1)
  ihave #Ha : (go_etcd_io.etcd.server.v3.auth.authInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Pa
  icases Ha with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, #HAC, -⟩
  ihave #Hcell := EtcdGrove.errVarCells_mem hmem $$ HAC
  iapply passSrcIs_of_cell $$ Hcell Hge

open Iris.ProofMode in
theorem passSrcIs_of_leaseNotFound (e : GoInterface) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.lease ⊢
      (globalAddr go_etcd_io.etcd.server.v3.lease.ErrLeaseNotFound ↦□ e : IProp GF) -∗
      passSrcIs e := by
  iintro #Pl #He
  ihave Hli : (go_etcd_io.etcd.server.v3.lease.leaseInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Pl
  icases Hli with ⟨-, -, -, -, -, -, -, #CNF, -⟩
  iapply passSrcIs_of_cell $$ CNF He

open Iris.ProofMode in
theorem passSrcIs_of_mvccReadErr (e : GoInterface) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc ⊢
      ((globalAddr go_etcd_io.etcd.server.v3.storage.mvcc.ErrFutureRev ↦□ e : IProp GF) ∨
        (globalAddr go_etcd_io.etcd.server.v3.storage.mvcc.ErrCompacted ↦□ e : IProp GF)) -∗
      passSrcIs e := by
  iintro #Pm #He
  ihave #Hm : (go_etcd_io.etcd.server.v3.storage.mvcc.mvccInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Pm
  icases Hm with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, #CC, #CF, -⟩
  icases He with (#He | #He)
  · iapply passSrcIs_of_cell $$ CF He
  · iapply passSrcIs_of_cell $$ CC He

open Iris.ProofMode in
/-- **A proposal's failure** (`propErrIs`) is one `togRPCError` may pass through only as a context
error, or a marshal error. -/
theorem passSrcIs_of_propErrIs (e : GoInterface) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3 ⊢
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth -∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors -∗
      propErrIs e -∗ passSrcIs e := by
  iintro #Pr #Pa #Pe #H
  iunfold propErrIs at H
  icases H with (#Hn | #Hau | ⟨%hM, -, -⟩ | ⟨%X, %HX, #HXe⟩)
  · iunfold raftPropErrIs at Hn
    icases Hn with (%Hn | #Hs | #Hd | #Hc)
    · iunfold passSrcIs; ileft; ipureintro; exact Hn
    · ihave ⟨#CS, -⟩ := raftPropErrCells $$ Pr
      iapply passSrcIs_of_cell $$ CS Hs
    · ihave ⟨-, #CD⟩ := raftPropErrCells $$ Pr
      iapply passSrcIs_of_cell $$ CD Hd
    · iunfold passSrcIs; iright; iright; ileft; iexact Hc
  · iapply passSrcIs_of_authErrVarIs $$ Pa Hau
  · iunfold passSrcIs; iright; iright; iright; ipureintro; exact hM
  · obtain ⟨m, hm, -, -⟩ := propErrVars_msg X HX
    iapply passSrcIs_of_errorsVar _ _ hm _ $$ Pe HXe

open Iris.ProofMode in
/-- **A put's apply error is an `*errorString`** (`passSrcIs`; `passSrcIs_of_appliedErrPut`'s cases). -/
theorem passSrcIs_of_appliedErrPut (E : apply.AEnv GF) (op : OpFull) (hm : apply.HeaderModel)
    (F : mvcc.Log) (err : GoInterface) (hne : err ≠ GoInterface.nil) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ⊢
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors -∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.lease -∗
      appliedErr E (apply.withHeader (irrPut op) hm) F err -∗ passSrcIs err := by
  iintro #Pa #Pe #Pl H
  have Hk : apply.dispatchKind (apply.withHeader (irrPut op) hm) = .put := by
    rw [dispatchKind_withHeader, irrPut_kind]
  iunfold appliedErr at H
  icases H with ⟨%ar, %v, #Hv, %He, Hr⟩
  iunfold resultIs at Hr
  icases Hr with ⟨%Hnn, %y, %y', %out, %Hs, %Hao, Hres, -⟩
  have Hstep := Hs.1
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
  rw [He]
  rcases o with k | ⟨l, ns⟩
  · simp only [apply.putAnswerIs, apply.putOutcomeIs]
    icases Hpo with ⟨-, Hrj⟩
    cases k with
    | corrupt =>
      simp only [apply.rejErrIs]
      iunfold txn.errVarIs at Hrj
      icases Hrj with ⟨%e, #Hc, %Hee⟩
      rw [Hee]
      iapply passSrcIs_of_errorsVar _ _ (by unfold go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs; mem_tac) _ $$ Pe Hc
    | noSpace =>
      simp only [apply.rejErrIs]
      iunfold txn.errVarIs at Hrj
      icases Hrj with ⟨%e, #Hc, %Hee⟩
      rw [Hee]
      iapply passSrcIs_of_errorsVar _ _ (by unfold go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs; mem_tac) _ $$ Pe Hc
    | auth =>
      simp only [apply.rejErrIs]
      icases Hrj with ⟨%Hn, #Ha⟩
      iunfold authApplyErrIs at Ha
      icases Ha with ⟨-, #Ha⟩
      iapply passSrcIs_of_authErrVarIs $$ Pa Ha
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
      simp only [apply.rejErrIs]
      icases Hrj with (Hrj | Hrj)
      · iunfold txn.errVarIs at Hrj
        icases Hrj with ⟨%e, #Hc, %Hee⟩
        rw [Hee]
        iapply passSrcIs_of_leaseNotFound $$ Pl Hc
      · iunfold txn.errVarIs at Hrj
        icases Hrj with ⟨%e, #Hc, %Hee⟩
        rw [Hee]
        iapply passSrcIs_of_errorsVar _ _ (by unfold go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs; mem_tac) _ $$ Pe Hc
  · simp only [apply.putAnswerIs, apply.putOutcomeIs, apply.noSpaceErrIs]
    icases Hpo with ⟨⟨-, Hns⟩, -⟩
    cases ns
    · simp only [Bool.false_eq_true, ↓reduceIte]
      icases Hns with %h
      exact absurd h hne
    · simp only [↓reduceIte]
      iunfold txn.errVarIs at Hns
      icases Hns with ⟨%e, #Hc, %Hee⟩
      rw [Hee]
      iapply passSrcIs_of_errorsVar _ _ (by unfold go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs; mem_tac) _ $$ Pe Hc

open Iris.ProofMode in
/-- **A transaction's apply error is an `*errorString`** (`passSrcIs`; kvscw P4, #84;
`passSrcIs_of_appliedErrTxn`'s cases). -/
theorem passSrcIs_of_appliedErrTxn (E : apply.AEnv GF) (tw : txn.TxnModelW)
    (hm : apply.HeaderModel) (F : mvcc.Log) (err : GoInterface) (hne : err ≠ GoInterface.nil) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ⊢
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors -∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.lease -∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc -∗
      appliedErr E (apply.withHeader (irrTxn tw) hm) F err -∗ passSrcIs err := by
  iintro #Pa #Pe #Pl #Pm H
  have Hk : apply.dispatchKind (apply.withHeader (irrTxn tw) hm) = .txn := by
    rw [dispatchKind_withHeader, irrTxn_kind]
  iunfold appliedErr at H
  icases H with ⟨%ar, %v, #Hv, %He, Hr⟩
  iunfold resultIs at Hr
  icases Hr with ⟨%Hnn, %y, %y', %out, %Hs, %Hao, Hres, -⟩
  have Hstep := Hs.1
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
  icases Hans with ⟨%op', %r, %Hop, Hpo⟩
  rw [He]
  rcases o with k | ⟨l, ns⟩
  · simp only [apply.txnAnswerIs, apply.txnOutcomeIs]
    icases Hpo with ⟨-, Hrj⟩
    cases k with
    | corrupt =>
      simp only [apply.rejErrIs]
      iunfold txn.errVarIs at Hrj
      icases Hrj with ⟨%e, #Hc, %Hee⟩
      rw [Hee]
      iapply passSrcIs_of_errorsVar _ _ (by unfold go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs; mem_tac) _ $$ Pe Hc
    | noSpace =>
      simp only [apply.rejErrIs]
      iunfold txn.errVarIs at Hrj
      icases Hrj with ⟨%e, #Hc, %Hee⟩
      rw [Hee]
      iapply passSrcIs_of_errorsVar _ _ (by unfold go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs; mem_tac) _ $$ Pe Hc
    | auth =>
      simp only [apply.rejErrIs]
      icases Hrj with ⟨%Hn, #Ha⟩
      iunfold authApplyErrIs at Ha
      icases Ha with ⟨-, #Ha⟩
      iapply passSrcIs_of_authErrVarIs $$ Pa Ha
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
      simp only [apply.rejErrIs]
      iunfold txn.checkErrIsAt at Hrj
      icases Hrj with ⟨Hrj, -⟩
      iunfold txn.checkErrIs at Hrj
      icases Hrj with (Hrj | Hrj | ⟨%ef, #Hc, %Hee⟩ | ⟨%ec, #Hc, %Hee⟩)
      · iunfold txn.errVarIs at Hrj
        icases Hrj with ⟨%e, #Hc, %Hee⟩
        rw [Hee]
        iapply passSrcIs_of_leaseNotFound $$ Pl Hc
      · iunfold txn.errVarIs at Hrj
        icases Hrj with ⟨%e, #Hc, %Hee⟩
        rw [Hee]
        iapply passSrcIs_of_errorsVar _ _ (by unfold go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs; mem_tac) _ $$ Pe Hc
      · rw [Hee]
        iapply passSrcIs_of_mvccReadErr $$ Pm; ileft; iexact Hc
      · rw [Hee]
        iapply passSrcIs_of_mvccReadErr $$ Pm; iright; iexact Hc
  · simp only [apply.txnAnswerIs, apply.txnOutcomeIs, apply.noSpaceErrIs]
    icases Hpo with ⟨⟨-, Hns⟩, -⟩
    cases ns
    · simp only [Bool.false_eq_true, ↓reduceIte]
      icases Hns with %h
      exact absurd h hne
    · simp only [↓reduceIte]
      iunfold txn.errVarIs at Hns
      icases Hns with ⟨%e, #Hc, %Hee⟩
      rw [Hee]
      iapply passSrcIs_of_errorsVar _ _ (by unfold go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs; mem_tac) _ $$ Pe Hc

open Iris.ProofMode in
/-- **A writing transaction's error is one `togRPCError` passes through only as a context error, or
a marshal error** (`passSrcIs`, kvscw P4, #84; the error outcome kept). -/
theorem txnErrOkM_pass (on : Bool) (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames)
    (tok : Option GoString) (F : mvcc.Log) (t : TxnModel) (Q : KVState → IProp GF)
    (err : GoInterface) (hne : err ≠ GoInterface.nil) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3 ⊢
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth -∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors -∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.lease -∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc -∗
      txnErrOkM on s E ρ tok F t Q err -∗
      txnErrOkM on s E ρ tok F t Q err ∗ passSrcIs err := by
  iintro #Pr #Pa #Pe #Pl #Pm H
  ihave Hp := persistent_entails_left
    (P := iprop(isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3 ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.lease ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc ∗
      txnErrOkM on s E ρ tok F t Q err))
    (Q := passSrcIs err)
    (by
      iintro ⟨#Pr, #Pa, #Pe, #Pl, #Pm, H⟩
      unfold txnErrOkM
      icases H with ⟨%tw, -, (⟨%hm, %rq', %Hw, Ha, -, -⟩ | ⟨#HpE, -⟩)⟩
      · subst Hw
        iapply passSrcIs_of_appliedErrTxn E tw hm F err hne $$ Pa Pe Pl Pm Ha
      · iapply passSrcIs_of_propErrIs $$ Pr Pa Pe HpE) $$ [H]
  · iframe Pr Pa Pe Pl Pm H
  icases Hp with ⟨⟨-, -, -, -, -, H⟩, #HU⟩
  iframe H HU

/-- An `etcdserver/errors` variable's error (`txn.errVarIs`) of `propErrVars` is a proposal's failure. -/
theorem propErrIs_errVarIs (X : GoString) (hX : X ∈ propErrVars) (e : GoInterface) :
    txn.errVarIs (GF := GF) X e ⊢ propErrIs e := by
  iintro #H
  iunfold txn.errVarIs at H
  icases H with ⟨%ei, #Hx, %hx⟩
  subst hx
  iapply propErrIs_var X hX _ $$ Hx

open Iris.ProofMode in
/-- **`Authenticate`'s errors, for `togRPCError`'s pass-through** (#84 part 2 F1): each is of `passSrcIs`
(`passedDesc`'s input), and a marshal error only with `notCtxTree` (the hint `L := proto.marshalErrIs` of
`AuthServer.Authenticate.spec`). All but `ErrLeaderChanged` and the auth variables are a proposal's
failure (`propErrIs`: `passSrcIs_of_propErrIs`, `marshalHint_of_propErrIs`); those two are `errors.New`
variables (their cells). -/
theorem authnPass_of_authnErrIs (e : GoInterface) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3 ⊢
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth -∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors -∗
      authnErrIs e -∗ passSrcIs e ∗ □ (⌜proto.marshalErrIs e⌝ -∗ notCtxTree e) := by
  iintro #Pr #Pa #Pe #H
  ihave #Hp : iprop(□ (propErrIs e -∗ passSrcIs e ∗ □ (⌜proto.marshalErrIs e⌝ -∗ notCtxTree e))) $$ []
  · iintro !> #Hq
    isplitl []
    · iapply passSrcIs_of_propErrIs $$ Pr Pa Pe Hq
    · iapply marshalHint_of_propErrIs $$ Pr Pa Pe Hq
  iunfold authnErrIs at H
  icases H with (#Hrd | ⟨#Hau, -⟩ | ⟨%M, #Hpf⟩)
  · iunfold readErrIs at Hrd
    icases Hrd with (%Hn | #Hc | #Hs | #Hl | #Ht)
    · iapply Hp
      iunfold propErrIs; ileft; unfold raftPropErrIs; ileft; ipureintro; exact Hn
    · iapply Hp
      iunfold propErrIs; ileft; unfold raftPropErrIs; iright; iright; iright; iexact Hc
    · iapply Hp
      iapply propErrIs_var go_etcd_io.etcd.server.v3.etcdserver.errors.ErrStopped
        (by unfold propErrVars; simp) _ $$ Hs
    · obtain ⟨⟨X', m⟩, hmem, hX⟩ := List.mem_map.1
        (show go_etcd_io.etcd.server.v3.etcdserver.errors.ErrLeaderChanged ∈
            go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs.map Prod.fst by
          unfold go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs; simp)
      simp only at hX
      subst hX
      ihave %h := notMarshal_of_errorsVar _ _ hmem _ $$ Pe Hl
      isplitl []
      · iapply passSrcIs_of_errorsVar _ _ hmem _ $$ Pe Hl
      · iintro !> %hM; exact absurd hM h
    · iapply Hp
      iapply propErrIs_var go_etcd_io.etcd.server.v3.etcdserver.errors.ErrTimeout
        (by unfold propErrVars; simp) _ $$ Ht
  · iunfold authErrVarAnyIs at Hau
    icases Hau with (%Hn | ⟨%g, %ea, %Hg, #Hge, %He⟩)
    · iapply Hp
      iunfold propErrIs; ileft; unfold raftPropErrIs; ileft; ipureintro; exact Hn
    subst He
    obtain ⟨⟨g', m⟩, hmem, rfl⟩ := List.mem_map.1 Hg.1
    ihave #Ha : (go_etcd_io.etcd.server.v3.auth.authInit : IProp GF) $$ []
    · iapply isPkgInit_access $$ Pa
    icases Ha with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, #HAC, -⟩
    ihave #Hcell := EtcdGrove.errVarCells_mem hmem $$ HAC
    ihave %h := notMarshal_of_cell _ _ _ $$ Hcell Hge
    isplitl []
    · iapply passSrcIs_of_cell $$ Hcell Hge
    · iintro !> %hM; exact absurd hM h
  · unfold propFailIs
    icases Hpf with (#H1 | ⟨#H2, -⟩ | #H3 | #H4 | #H5 | #H6 | #H7)
    · iapply Hp
      iapply propErrIs_errVarIs go_etcd_io.etcd.server.v3.etcdserver.errors.ErrTooManyRequests
        (by unfold propErrVars; simp) _ $$ H1
    · iapply Hp
      iunfold propErrIs; iright; ileft; iexact H2
    · iunfold marshalErrIs at H3
      icases H3 with ⟨-, #Hnc, %hM, #Hm⟩
      iapply Hp
      iunfold propErrIs; iright; iright; ileft
      isplitl []
      · ipureintro; exact hM
      isplitl []
      · iexact Hm
      iexact Hnc
    · iapply Hp
      iapply propErrIs_errVarIs go_etcd_io.etcd.server.v3.etcdserver.errors.ErrRequestTooLarge
        (by unfold propErrVars; simp) _ $$ H4
    · iapply Hp
      iunfold propErrIs; ileft; iexact H5
    · unfold ctxPropErrIs
      icases H6 with (#C | #C | #C | #C)
      · iapply Hp
        iapply propErrIs_errVarIs go_etcd_io.etcd.server.v3.etcdserver.errors.ErrCanceled
          (by unfold propErrVars; simp) _ $$ C
      · iapply Hp
        iapply propErrIs_errVarIs go_etcd_io.etcd.server.v3.etcdserver.errors.ErrTimeout
          (by unfold propErrVars; simp) _ $$ C
      · iapply Hp
        iapply propErrIs_errVarIs go_etcd_io.etcd.server.v3.etcdserver.errors.ErrTimeoutDueToLeaderFail
          (by unfold propErrVars; simp) _ $$ C
      · iapply Hp
        iapply propErrIs_errVarIs go_etcd_io.etcd.server.v3.etcdserver.errors.ErrTimeoutDueToConnectionLost
          (by unfold propErrVars; simp) _ $$ C
    · iapply Hp
      iapply propErrIs_errVarIs go_etcd_io.etcd.server.v3.etcdserver.errors.ErrStopped
        (by unfold propErrVars; simp) _ $$ H7

open Iris.ProofMode in
/-- **What `togRPCError` made of a `Put` error** (kvscw P4, #84): its gRPC error has a description
that is no KV refusal's, or key-not-found's, when `Put`'s error was `errors.ErrKeyNotFound` (the map's
value at that key only, `grpcErrMapOk`), with, at no lease, the client's update fired at a state where
the put is refused (`putRefusedRes`; a proposal's failure is never that error,
`propErrIs_ne_keyNotFound`). By `togRPCError`'s branch (`grpcErrOut`): passed through, a context
error's description (`passedDesc`; not a marshal error, `srvKVAnsM.passL`); mapped, the map's value;
the fallback, `srvKVAnsM.errP`'s. -/
theorem putErrDesc_of_grpcErrOut [_root_.Perennial.context.Assumptions] (o : OpFull) (Q : KVState → IProp GF) (e err : GoInterface)
    (hne : e ≠ GoInterface.nil) :
    isPkgInit (PROP := IProp GF) pkg_id.context ⊢
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3 -∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth -∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors -∗
      passSrcIs e -∗ (putRefusedRes o Q e ∨ propErrIs e) -∗
      grpcErrOut kvMsgOk e err (proto.marshalErrIs e) -∗
      putErrDesc o Q (permDescOf e) err := by
  iintro #Pc #Pr #Pa #Pe #Hs Hc #G
  iunfold putErrDesc
  ihave #Hcd := ctxDescP_of_init kvMsgOk (by kvok_tac) $$ Pc
  iunfold grpcErrOut at G
  icases G with ⟨%mp, %M, %kf, %kc, %ka, -, -, -, -, -, -, #HMA, #Hbr⟩
  icases Hbr with (⟨%Hee, #Hcp, %HnL⟩ | %Hmap | ⟨-, %mfb, #Dfb, %Hfb⟩)
  · subst Hee
    ihave ⟨%md, #Dd, %Hd⟩ := passedDesc kvMsgOk _ hne $$ Hs %HnL Hcd Hcp
    iexists md
    iframe Dd
    isplitl []
    · ileft; ipureintro; exact Hd.1
    iapply permDescOf_other _ _ Hd.2
  · ihave ⟨%mv, #Dv, -, %Hv2, #Gv, #Wv⟩ := grpcErrMapAuthOk_valAll hne $$ HMA %Hmap
    iexists mv
    iframe Dv Wv
    by_cases hm : mv = go_etcd_io.etcd.cache.v3.keyNotFoundDesc
    · ihave #Hk := Gv $$ %hm
      iright
      isplitr
      · ipureintro; exact hm
      iintro %hl
      icases Hc with (Hr | #Hp)
      · cases e with
        | nil => exact absurd rfl hne
        | ok ei => ?_
        iunfold putRefusedRes at Hr
        iapply Hr $$ %hl
        iunfold txn.errVarIs
        iexists ei
        iframe Hk
        ipureintro; rfl
      · ihave %Hne := propErrIs_ne_keyNotFound e e hne $$ Pr Pa Pe Hk Hp
        exact absurd rfl Hne
    · ileft; ipureintro
      simp only [go_etcd_io.etcd.cache.v3.kvRefusalDescs, List.mem_cons, List.not_mem_nil,
        _root_.or_false]
      rintro (h' | h' | h')
      · exact hm h'
      · exact Hv2.1 h'
      · exact Hv2.2 h'
  · iexists mfb
    iframe Dfb
    isplitl []
    · ileft; ipureintro; exact Hfb.1
    iapply permDescOf_other _ _ Hfb.2

open Iris.ProofMode in
/-- **`executeTxn`'s wrap of a done context's error** (`txn.txnRangeErr`; kvscw P4, #84; as the
`rangeKeys` wrap's cases of `rangeErrOther_facts` and `rangeErrOther_ne_keyNotFound`): not
`errors.ErrKeyNotFound`, and, passed through by `togRPCError` (`ctxPassed`), of a description that is
no KV refusal's (the model's `*errors.errorString`: a context error's, `ctxErrDescs`; Go's
`*fmt.wrapError`: its prefix's, `"applyTxn: failed Range: "`). -/
theorem txnRangeErr_facts (e kn : GoInterface) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors ⊢
      go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.ctxErrDescs -∗
      (globalAddr go_etcd_io.etcd.server.v3.etcdserver.errors.ErrKeyNotFound ↦□ kn : IProp GF) -∗
      txn.txnRangeErr e -∗
      ⌜e ≠ kn⌝ ∗ (ctxPassed e -∗ ∃ m : GoString, go_etcd_io.etcd.cache.v3.descIs e m ∗
        ⌜m ∉ go_etcd_io.etcd.cache.v3.kvRefusalDescs⌝) := by
  iintro #Pe #Hcd #Hkn #Hk
  ihave #CK := errKeyNotFound_cell $$ Pe
  iunfold go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.ctxErrDescs at Hcd
  icases Hcd with ⟨⟨%ecn, #Hcn, %mcn, #Dcn, %Hdcn⟩, ⟨%ede, #Hde, %mde, #Dde, %Hdde⟩⟩
  ihave #Hcx : iprop(□ ∀ x : GoInterface, ((globalAddr _root_.Perennial.context.Canceled ↦□ x : IProp GF) ∨
      (globalAddr _root_.Perennial.context.DeadlineExceeded ↦□ x : IProp GF)) -∗
      ∃ m : GoString, go_etcd_io.etcd.cache.v3.descIs x m ∗ ⌜rangeErrMsgOk m⌝) $$ []
  · iintro !> %x (#Hx | #Hx)
    · icombine Hx Hcn gives %h; subst h; iexists mcn; iframe Dcn; ipureintro; exact Hdcn
    · icombine Hx Hde gives %h; subst h; iexists mde; iframe Dde; ipureintro; exact Hdde
  iunfold txn.txnRangeErr at Hk
  icases Hk with ⟨-, ⟨%ii, %inner, %Hii, #Hw⟩, -⟩
  subst Hii
  iunfold EtcdGrove.fmt.errorfWrapIs at Hw
  iunfold EtcdGrove.errVarCell at CK
  icases CK with ⟨%xk, #HK, #CKc⟩
  icombine Hkn HK gives %h1
  subst h1
  icases Hw with (#HM | #HW)
  · iunfold EtcdGrove.fmt.modelErrIs at HM
    icases HM with ⟨%y, %Hy, %s, #Hc, -⟩
    subst Hy
    ihave %Hyk := EtcdGrove.errStrCell_ne y xk _ _
      (fun h => absurd (congrArg List.head? h) (by simp)) $$ Hc CKc
    isplitr
    · ipureintro
      intro h; apply Hyk; injection h with h; injection h with _ hv
      exact go.intoVal_inj (V := Loc) hv
    iintro #Hp
    iunfold ctxPassed at Hp
    have hl := EtcdGrove.errorString_errLeaf y
    ihave #Hx' := Hp $$ %(⟨go.GoType.PointerType _root_.Perennial.errors.errorString.ty, #y⟩ : GoInterfaceOk)
      %(And.intro rfl ⟨hl.2.1, hl.2.2.1⟩)
    ihave ⟨%m, #Dm, %Hm⟩ := Hcx $$ Hx'
    iexists m
    iframe Dm
    ipureintro; exact Hm.2.2.1
  ihave ⟨%s, #Hds⟩ := go_etcd_io.etcd.cache.v3.wrapErrIs_descIs _ _ _ $$ HW
  iunfold EtcdGrove.fmt.wrapErrIs at HW
  icases HW with ⟨%Hm, -, -⟩
  isplitr
  · ipureintro
    intro h; simp only [interface.mkOk] at h; injection h with h; subst h
    exact absurd Hm.2.1 (EtcdGrove.ErrorStringLeaf.leaf #xk).2.1
  iintro -
  iexists _
  iframe Hds
  ipureintro
  exact (rangeErrMsgOk_of_prefix _ _
    (by unfold go_etcd_io.etcd.cache.v3.futureRevDesc; decide)
    (by unfold go_etcd_io.etcd.cache.v3.compactedDesc; decide)
    (by unfold go_etcd_io.etcd.cache.v3.kvRefusalDescs go_etcd_io.etcd.cache.v3.keyNotFoundDesc go_etcd_io.etcd.cache.v3.dupKeyDesc go_etcd_io.etcd.cache.v3.tooManyOpsDesc; decide)
    (by unfold go_etcd_io.etcd.cache.v3.authNotEnabledDesc; decide)).2.2.1

open Iris.ProofMode in
/-- **What `togRPCError` made of a read-only `Txn`'s error** (kvscw P4, #84; `txnRoErrIs`): a
description that is no KV refusal's. By `togRPCError`'s branch (`grpcErrOut`): passed through, mvcc's
two (keys of the map, `grpcErrMapOk_keyKV`), the others a context error's or the wrap's prefix's
(`rangeErrOther_facts`, `txnRangeErr_facts`); mapped, the map's value at a key other than
`errors.ErrKeyNotFound`'s; the fallback, `srvKVAnsM.errP`'s. -/
theorem txnRoErrDesc_of_grpcErrOut (L : Prop) (e err : GoInterface) (hne : e ≠ GoInterface.nil) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ⊢
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc -∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth -∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors -∗
      txnRoErrIs e -∗
      grpcErrOut (fun m => m ∉ go_etcd_io.etcd.cache.v3.kvRefusalDescs) e err L -∗
      ∃ m : GoString, go_etcd_io.etcd.cache.v3.descIs err m ∗
        ⌜m ∉ go_etcd_io.etcd.cache.v3.kvRefusalDescs⌝ := by
  iintro #Pv #Pm #Pa #Pe #H #G
  ihave #Hv : (go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.v3rpcInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Pv
  icases Hv with ⟨-, -, -, -, -, -, -, -, #Hcd, -⟩
  iunfold grpcErrOut at G
  icases G with ⟨%mp, %M, %kf, %kc, %ka, -, -, #Hkf, #Hkc, #HM, -, -, #Hbr⟩
  ihave %HM0 : ⌜(M !! kf).isSome ∧ (M !! kc).isSome⌝ $$ []
  · iunfold go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.grpcErrMapOk at HM
    icases HM with ⟨%h, -⟩
    ipureintro; exact h.2
  ihave #CKc := errKeyNotFound_cell $$ Pe
  ihave #Hnk := errorsNewVar_of_errVarCell _ _ $$ CKc
  iunfold EtcdGrove.errorsNewVar at Hnk
  icases Hnk with ⟨%xk, #Hkn, -⟩
  ihave %Hkn0 := mvccReadErrs_ne_keyNotFound kf kc _ $$ Pm Pe Hkf Hkc Hkn
  -- the description of a map key (a passed-through mvcc error) or of a map value
  ihave #Hkey : iprop(□ ∀ k : GoInterface, ∀ kn : GoInterface,
      (globalAddr go_etcd_io.etcd.server.v3.etcdserver.errors.ErrKeyNotFound ↦□ kn) -∗
      ⌜(M !! k).isSome⌝ -∗ ⌜k ≠ kn⌝ -∗
      ∃ m : GoString, go_etcd_io.etcd.cache.v3.descIs k m ∗
        ⌜m ∉ go_etcd_io.etcd.cache.v3.kvRefusalDescs⌝) $$ []
  · iintro !> %k %kn #Hkn %hk %hkn
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hk
    ihave ⟨%mk, #Dk, -, %Hk2, #Gk⟩ := go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.grpcErrMapOk_keyKV $$ HM %hv
    iexists mk
    iframe Dk
    iapply notKvRefusal_of_map _ _ mk hkn Hk2 $$ Gk Hkn
  ihave #Hval : iprop(□ ∀ kn : GoInterface,
      (globalAddr go_etcd_io.etcd.server.v3.etcdserver.errors.ErrKeyNotFound ↦□ kn) -∗
      ⌜M !! e = some err⌝ -∗ ⌜e ≠ kn⌝ -∗
      ∃ m : GoString, go_etcd_io.etcd.cache.v3.descIs err m ∗
        ⌜m ∉ go_etcd_io.etcd.cache.v3.kvRefusalDescs⌝) $$ []
  · iintro !> %kn #Hkn %hm %hkn
    ihave ⟨%mv, #Dv, -, %Hv2, #Gv⟩ := go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.grpcErrMapOk_valKV $$ HM %hm
    iexists mv
    iframe Dv
    iapply notKvRefusal_of_map _ _ mv hkn Hv2 $$ Gv Hkn
  iunfold txnRoErrIs at H
  icases H with (#Hau | #Hrd | #Hc | #Hk)
  rotate_left 2
  · -- mvcc's two
    iunfold txn.checkRoErrIs at Hc
    icases Hc with (⟨%ef, #Hf, %He⟩ | ⟨%ec, #Hcc, %He⟩)
    · icombine Hkf Hf gives %h
      subst He; subst h
      icases Hbr with (⟨%Hee, -⟩ | %Hmap | ⟨-, %mfb, #Dfb, %Hfb⟩)
      · subst Hee
        iapply Hkey $$ Hkn %HM0.1 %Hkn0.1
      · iapply Hval $$ Hkn %Hmap %Hkn0.1
      · iexists mfb; iframe Dfb; ipureintro; exact Hfb
    · icombine Hkc Hcc gives %h
      subst He; subst h
      icases Hbr with (⟨%Hee, -⟩ | %Hmap | ⟨-, %mfb, #Dfb, %Hfb⟩)
      · subst Hee
        iapply Hkey $$ Hkn %HM0.2 %Hkn0.2
      · iapply Hval $$ Hkn %Hmap %Hkn0.2
      · iexists mfb; iframe Dfb; ipureintro; exact Hfb
  · -- the wrap
    ihave ⟨%Hekn, #Hpt⟩ := txnRangeErr_facts e _ $$ Pe Hcd Hkn Hk
    icases Hbr with (⟨%Hee, #Hcp, -⟩ | %Hmap | ⟨-, %mfb, #Dfb, %Hfb⟩)
    · subst Hee
      iapply Hpt $$ Hcp
    · iapply Hval $$ Hkn %Hmap %Hekn
    · iexists mfb; iframe Dfb; ipureintro; exact Hfb
  all_goals
    ihave #Hoth : iprop(authErrVarIs e ∨ readErrIs e ∨ mvcc.rangeKeysErr e) $$ []
    · first | (ileft; iexact Hau) | (iright; ileft; iexact Hrd)
    ihave #Hcdp := ctxDescP_of_descs $$ Hcd
    ihave ⟨-, #Hpt⟩ := rangeErrOther_facts rangeErrMsgOk (fun s => (rangeKeys_msgOk s).1) e kf kc hne $$ Pm Pa Pe Hcdp Hkf Hkc Hoth
    ihave %Hekn := rangeErrOther_ne_keyNotFound e _ hne $$ Pa Pe Hkn Hoth
    icases Hbr with (⟨%Hee, #Hcp, -⟩ | %Hmap | ⟨-, %mfb, #Dfb, %Hfb⟩)
    · ihave ⟨%md, #Dd, %Hd⟩ := Hpt $$ Hcp
      subst Hee
      iexists md
      iframe Dd
      ipureintro; exact Hd.2.2.1
    · iapply Hval $$ Hkn %Hmap %Hekn
    · iexists mfb; iframe Dfb; ipureintro; exact Hfb

/-- **What a failed writing `Txn`'s gRPC error says** (kvscw P4, #84; `putErrDesc`'s): a description
`m` that is no KV refusal's, or key-not-found's, with, for a plain transaction or (#90, 2026-12-08) a
leased one (`txnPlainL`), the client's update `Q` fired at a state where the transaction is refused
(`txnRefusedAt`). -/
def txnErrDesc (t : TxnModel) (Q : KVState → IProp GF) (err : GoInterface) : IProp GF :=
  iprop(∃ m : GoString, go_etcd_io.etcd.cache.v3.descIs err m ∗
    (⌜m ∉ go_etcd_io.etcd.cache.v3.kvRefusalDescs⌝ ∨
      (⌜m = go_etcd_io.etcd.cache.v3.keyNotFoundDesc⌝ ∗
        (⌜txn.txnPlainK t ∨ txnPlainL t⌝ -∗ ∃ σ : KVState, Q σ ∗ ⌜txnRefusedAt t σ⌝))))

open Iris.ProofMode in
/-- **What `togRPCError` made of a writing `Txn`'s error** (kvscw P4, #84;
`putErrDesc_of_grpcErrOut`'s, with `txnRefusedRes`). -/
theorem txnErrDesc_of_grpcErrOut (t : TxnModel) (Q : KVState → IProp GF) (L : Prop)
    (e err : GoInterface) (hne : e ≠ GoInterface.nil) (hL : proto.marshalErrIs e → L) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ⊢
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3 -∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth -∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors -∗
      passSrcIs e -∗ (txnRefusedRes t Q e ∨ propErrIs e) -∗
      grpcErrOut (fun m => m ∉ go_etcd_io.etcd.cache.v3.kvRefusalDescs) e err L -∗
      txnErrDesc t Q err := by
  iintro #Pv #Pr #Pa #Pe #Hs Hc #G
  iunfold txnErrDesc
  ihave #Hv : (go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.v3rpcInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Pv
  icases Hv with ⟨-, -, -, -, -, -, -, -, #Hcd, -⟩
  iunfold grpcErrOut at G
  icases G with ⟨%mp, %M, %kf, %kc, %ka, -, -, -, -, #HM, -, -, #Hbr⟩
  icases Hbr with (⟨%Hee, #Hcp, %HnL⟩ | %Hmap | ⟨-, %mfb, #Dfb, %Hfb⟩)
  · subst Hee
    ihave #Hcdp := ctxDescP_of_descs $$ Hcd
    ihave ⟨%md, #Dd, %Hd⟩ := passedDesc rangeErrMsgOk _ hne $$ Hs %(fun h => HnL (hL h)) Hcdp Hcp
    iexists md
    iframe Dd
    ileft; ipureintro; exact Hd.2.2.1
  · ihave ⟨%mv, #Dv, -, %Hv2, #Gv⟩ := go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.grpcErrMapOk_valKV $$ HM %Hmap
    iexists mv
    iframe Dv
    by_cases hm : mv = go_etcd_io.etcd.cache.v3.keyNotFoundDesc
    · ihave #Hk := Gv $$ %hm
      iright
      isplitr
      · ipureintro; exact hm
      iintro %hl
      icases Hc with (Hr | #Hp)
      · cases e with
        | nil => exact absurd rfl hne
        | ok ei => ?_
        iunfold txnRefusedRes at Hr
        iapply Hr $$ %hl
        iunfold txn.errVarIs
        iexists ei
        iframe Hk
        ipureintro; rfl
      · ihave %Hne := propErrIs_ne_keyNotFound e e hne $$ Pr Pa Pe Hk Hp
        exact absurd rfl Hne
    · ileft; ipureintro
      simp only [go_etcd_io.etcd.cache.v3.kvRefusalDescs, List.mem_cons, List.not_mem_nil,
        _root_.or_false]
      rintro (h' | h' | h')
      · exact hm h'
      · exact Hv2.1 h'
      · exact Hv2.2 h'
  · iexists mfb
    iframe Dfb
    ileft; ipureintro; exact Hfb

/-- **`raftKV`'s `Put` conjunct in the server's auth mode, from `EtcdServer.Put.spec`** (the auth
component's stage 4). -/
theorem kvPutOk_of_serverM (hPut : EtcdServer.Put.spec (GF := GF) (hG := hG))
    (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (wl : Option KVWl) (c : w64) (F : mvcc.Log)
    (d : KVDep GF) (n : Nat) (tok : Option GoString)
    (L₁ : List EntryModel := []) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        isServerReqM ρ.kv.au s E ρ ⊢
      kvPutOk s (srvKVAnsM ρ.kv.au s E ρ γr wl c F d n tok L₁) := by
  iintro ⟨#Hpkg, #Hsrv⟩
  ihave %hEon := isServerReqM_authOn _ s E ρ $$ Hsrv
  iunfold kvPutOk
  iintro %ctx %r %o !> %Φ ⟨Hcall, #Hr, #HrH, %Hok⟩ HΦ
  have hd : kvDepPreML ρ.kv.au ρ.kv.lm wl d (.put o) := Hok.2.2
  simp only [srvKVAnsM]
  icases Hcall with ⟨Hcall, Hrc, Hdep, #HF, -, #HtokK, #Hpin, HL₁⟩
  iunfold srvCall at Hcall
  icases Hcall with ⟨%ci, %cd, %Hci, #Hctx, #Hlib, #Hspan, -, -, Hcred, Hrd⟩
  subst Hci
  ihave ⟨Hard, Hrc⟩ := srvRdCall_rd s E γr c $$ Hrc
  ihave HL₁' : iprop(|==> srvReqLogLb ρ.raft L₁) $$ [HL₁]
  · cases L₁ with
    | nil => iapply srvReqLogLb_nil
    | cons e L => imodintro; iexact HL₁
  imod HL₁' with #HL₁'
  wp_apply hPut s E ρ wl ci cd tok r o (opDepQ d) F L₁ $$ [Hrd Hard Hcred Hdep] as %resp %err ⟨Hrd, Hard, Hres⟩
  · iframe #; iframe Hrd Hard Hcred
    isplitr
    · ipureintro; exact hd.2
    -- the gate is `Put.spec`'s, found by unification (off, the permit ignores it)
    iapply putPermitM_of_dep ρ.kv.au s E ρ γr tok d o _ ?hGb wl hd $$ Hdep
    case hGb => intro h hm; exact hdrBoundM_tok s E _ hm
  ihave Hrc := Hrc $$ Hard
  iapply HΦ
  iunfold kvAnswer
  icases Hres with (⟨%Herr, %hm, %x, %x', %oc, %skip, %Hst, Hpo, Hhdr, #Hrtc, #Hcert, HMint, #Hwit, Hcok,
    Hrcpt, %Hwf, ⟨%ltq, %Hltq, HQv⟩, #Hhb, #Hgate⟩ | ⟨%Hre, #HaE, #HpW, Hfail⟩)
  · obtain ⟨Hstep, ⟨l, rfl⟩, HFx⟩ := Hst
    subst Herr
    -- Pass the lease check through to the successful reply.
    ihave HQv : iprop(∃ lt, ⌜(ρ.kv.lm = .none → lt = []) ∧
        ¬ (kvStateOf x.log lt).leaseMissing o.leaseID⌝ ∗ opDepQ d (kvStateOf x.log lt)) $$ [HQv]
    · iexists ltq; iframe HQv; ipureintro; exact Hltq
    simp only [apply.putOutcomeIs, apply.noSpaceErrIs, Bool.false_eq_true, ↓reduceIte]
    icases Hpo with ⟨#Hresp, -⟩
    ihave #Hresp' := Hresp
    iunfold txn.putResponseIs at Hresp'
    icases Hresp' with ⟨%Hrn, %h, %pk, #Hhf, %Hhn, #Hrev, -⟩
    iunfold apply.appliedHdr at Hhdr
    icases Hhdr with ⟨Hown, %Hlen⟩
    ileft
    isplitr
    · ipureintro; exact ⟨trivial, Hrn⟩
    iexists h, W64 (x.log.length : Int)
    ihave ⟨#Hhf2, Hw, Hri⟩ := hdr_of_own _ h (W64 (x.log.length : Int)) (mvcc.api.mvccReaders E.γ 1)
      (w64_rev_ne_zero _ (by omega) (by have := Hlen.2; omega)) $$ [$Hown]
    · iframe #; ipureintro; exact Hhn
    iframe Hhf2 Hw Hri
    iframe Hrc
    isplitl; rotate_left
    · iintro %hon
      ihave ⟨%L, %Hga, #HpAf⟩ := Hgate $$ %hon
      iunfold writeGrantOn
      iexists hm, L
      iframe HpAf
      isplitr
      · ipureintro; exact Hga
      rw [hon]
      iapply hdrBoundM_tok $$ Hhb
    iunfold putAppliedOk
    iframe Hrd
    iunfold putApplied
    iexists hm, x, x', l, skip
    iframe Hrtc Hcert HMint Hwit Hcok Hrcpt HQv
    isplitr
    · ipureintro; exact ⟨Hstep, rfl, HFx, Hlen.1, Hlen.2⟩
    simp only [apply.putOutcomeIs, apply.noSpaceErrIs, Bool.false_eq_true, ↓reduceIte]
    iframe Hresp
    try (ipureintro; exact Hwf)
  · obtain ⟨rfl, Hne⟩ := Hre
    iright
    isplitr
    · iapply srvErrIs_of_applyErrIs _ Hne $$ HaE
    -- (kvscw, #84) the error's `Error()` is no KV refusal's description, unless it is a map key
    ihave #Pa : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth $$ []
    · iPkgInit
    ihave #Pr : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3 $$ []
    · iPkgInit
    ihave #Pe : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors $$ []
    · iPkgInit
    ihave #Pl : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.lease $$ []
    · iPkgInit
    simp only
    iframe Hrc HpW
    iunfold putErrOk
    iframe Hrd
    iunfold putErr
    icases Hfail with (⟨%hm, Herr, -, HrR, -⟩ | ⟨#HpE, Hdep⟩)
    · ihave HmM := persistent_entails_left
        (P := iprop(isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ∗
          isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors ∗
          isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.lease ∗
          appliedErr E (apply.withHeader (irrPut o) hm) F err))
        (Q := iprop(⌜¬ proto.marshalErrIs err⌝))
        (by iintro ⟨#Pa, #Pe, #Pl, H⟩; iapply notMarshal_of_appliedErrPut E o hm F err Hne $$ Pa Pe Pl H)
        $$ [Herr]
      · iframe Pa Pe Pl Herr
      icases HmM with ⟨⟨-, -, -, Herr⟩, %hM⟩
      ihave HpS := persistent_entails_left
        (P := iprop(isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ∗
          isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors ∗
          isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.lease ∗
          appliedErr E (apply.withHeader (irrPut o) hm) F err))
        (Q := passSrcIs err)
        (by iintro ⟨#Pa, #Pe, #Pl, H⟩; iapply passSrcIs_of_appliedErrPut E o hm F err Hne $$ Pa Pe Pl H)
        $$ [Herr]
      · iframe Pa Pe Pl Herr
      icases HpS with ⟨⟨-, -, -, Herr⟩, #HpS⟩
      ihave HmU := persistent_entails_left
        (P := iprop(isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ∗
          appliedErr E (apply.withHeader (irrPut o) hm) F err))
        (Q := errMsgUnlisted err kvMsgOk)
        (by iintro ⟨#Pa, H⟩; iapply errMsgUnlisted_of_appliedErrPut E o hm F err Hne $$ Pa H)
        $$ [Herr]
      · iframe Pa Herr
      icases HmU with ⟨⟨-, Herr⟩, #HmU⟩
      iframe HmU HpS
      isplitr
      · iintro !> %h; exact absurd h hM
      isplitl [Herr]
      · ileft; iexists hm; iexact Herr
      ileft; iexact HrR
    · isplitr
      · iapply marshalHint_of_propErrIs $$ Pr Pa Pe HpE
      isplitr
      · iapply errMsgUnlisted_of_errMsgP
        iapply errMsgP_of_propErrIs _ Hne $$ Pr Pa Pe HpE
      isplitl [Hdep]
      · iright; iexact Hdep
      isplitl []
      · iright; iexact HpE
      iapply passSrcIs_of_propErrIs $$ Pr Pa Pe HpE

/-- **`raftKV`'s `Range` conjunct in the server's auth mode, from `EtcdServer.Range.spec`** (in a
mode other than `.any`, with the store's range check as the server keeps it, `srvAuthLb`). -/
theorem kvRangeOk_of_serverM (hRange : EtcdServer.Range.spec (GF := GF) (hG := hG))
    (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (wl : Option KVWl) (c : w64) (F : mvcc.Log)
    (d : KVDep GF) (n : Nat) (tok : Option GoString)
    (L₁ : List EntryModel := []) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ ⌜E.authMode ≠ .any⌝ ∗
        isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E γr ∗ srvAuthLb s E ⊢
      kvRangeOk s (srvKVAnsM ρ.kv.au s E ρ γr wl c F d n tok L₁) := by
  iintro ⟨#Hpkg, %Hany, #Hsrv, #Hsrd, #Hlb⟩
  iunfold kvRangeOk
  iintro %ctx %r %o !> %Φ ⟨Hcall, #Hr, %Hok⟩ HΦ
  simp only [srvKVAnsM]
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
  icases Hres with (⟨%Herr, #Hcls, Hok'⟩ | ⟨%Hre, #HaE, #HrO, -, #HrR⟩)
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
      ihave #Pm : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc $$ []
      · iPkgInit
      ihave #Pa : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth $$ []
      · iPkgInit
      ihave #Pe : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors $$ []
      · iPkgInit
      iapply errMsgUnlisted_of_errMsgP
      iapply errMsgP_of_rangeErrOut _ _ _ _ _ _ _ Hne $$ Pm Pa Pe HrO
    simp only
    iframe Hrc Hcred Hlt HrO HrR

/-- **`raftKV`'s `Txn` conjunct in the server's auth mode, from `EtcdServer.Txn.spec`** (as the
other conjuncts). -/
theorem kvTxnOk_of_serverM (hTxn : EtcdServer.Txn.spec (GF := GF) (hG := hG))
    (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (wl : Option KVWl) (c : w64) (F : mvcc.Log)
    (d : KVDep GF) (n : Nat) (tok : Option GoString)
    (L₁ : List EntryModel := []) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ ⌜E.authMode ≠ .any⌝ ∗
        isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E γr ∗ srvAuthLb s E ⊢
      kvTxnOk s (srvKVAnsM ρ.kv.au s E ρ γr wl c F d n tok L₁) := by
  iintro ⟨#Hpkg, %Hany, #Hsrv, #Hsrd, #Hlb⟩
  iunfold kvTxnOk
  iintro %ctx %r %cs %ts %es %n' !> %Φ ⟨Hcall, #Hr, #HrH, %Hok⟩ HΦ
  obtain ⟨Hck, Hdp, HivT, HivE, Hin, Hro⟩ := Hok
  obtain ⟨ts', es', hts, hes, hm⟩ := txnModelOf_of_check Hck
  simp only [srvKVAnsM] at Hin ⊢
  simp only [kvDepPreML, kvDepPreL, kvLeaseOkML] at Hro
  obtain ⟨Hro, Hrw⟩ := Hro
  icases Hcall with ⟨Hcall, Hrc, Hdep, #HF, #Hn, #HtokK, #Hpin, -⟩
  iunfold srvCall at Hcall
  icases Hcall with ⟨%ci, %cd, %Hci, #Hctx, #Hlib, #Hspan, #Hstc, #Hct, Hcred, Hlt⟩
  subst Hci
  ihave #HrtU := txnReqIsU_txnRequestIsU r cs ts es ts' es' hts hes (txnCheck_wireOk _ _ _ _ Hck) $$ Hr
  ihave #HrtF := txnReqHidden_frozen r cs ts es ts' es' hts hes (txnCheck_wireOk _ _ _ _ Hck) $$ [$Hr $HrH]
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
    wp_apply hT $$ [Hlt Hcred Hrc Hdep] as %resp %err ⟨Hlt, Hrc, Hres⟩
    · iframe #; iframe Hlt Hcred Hrc Hdep
      isplitr
      · simp only [traceutil.ownTraceOpt]; itrivial
      ipureintro; exact ⟨fun h => h.elim, fun _ => Hdp t hm, Hrw t hm hro⟩
    iapply HΦ
    iunfold kvAnswer
    icases Hres with (⟨%Herr, Hok', #Hgate⟩ | ⟨%Hre, #HaE, Hfail⟩)
    · obtain ⟨rfl, Hrn⟩ := Herr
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
      iright
      isplitr
      · iapply srvErrIs_of_applyErrIs _ Hne $$ HaE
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
      ihave ⟨Hfail, #Hhint⟩ := txnErrOkM_hint _ _ _ _ _ _ _ _ _ Hne $$ Pr Pa Pe Pl Pm Hfail
      isplitr
      · iintro !> %hL
        obtain ⟨t', ht', -, hM⟩ := hL
        iapply Hhint; ipureintro; exact hM
      ihave ⟨Hfail, #HmU⟩ := txnErrOkM_unlisted _ _ _ _ _ _ _ _ _ Hne $$ Pr Pa Pe Hfail
      ihave ⟨Hfail, #HpS⟩ := txnErrOkM_pass _ _ _ _ _ _ _ _ _ Hne $$ Pr Pa Pe Pl Pm Hfail
      isplitr
      · iexact HmU
      simp only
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
    icases Hres with (⟨%Herr, #Hcls, Hok'⟩ | ⟨%Hne, #HaE, -, #HeR⟩)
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
    · imodintro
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
      ihave #Pa : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth $$ []
      · iPkgInit
      ihave #Pe : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors $$ []
      · iPkgInit
      isplitr
      · iapply errMsgUnlisted_of_txnRoErrIs _ Hne $$ Pa Pe HeR
      simp only
      iframe Hrc Hlt
      iexists t
      isplitr
      · ipureintro; exact hm
      simp only [hro, ↓reduceIte]
      iframe Hcred HeR

/-- **`raftKV`'s getters, from the server's** (`KV().Rev()`: strict M1, `KV.Rev.contract` at the
store handle's dynamic type (`shapes.law`), with the thread's token (`revR`) and a reader's update
from the store invariant (`au_read`, at the read side's floor); `Cluster().ID()`, `MemberID`,
`Term`, `Leader`). -/
theorem kvGetOk_of_serverM (hKV : EtcdServer.KV.spec (GF := GF) (hG := hG))
    (hsh : mvcc.api.shapes.law (GF := GF) (hG := hG))
    (hP : mvcc.api.persistent.law (GF := GF) (hG := hG))
    (hR : mvcc.api.mvccState_reachable.law (GF := GF) (hG := hG))
    (hCl : EtcdServer.Cluster.spec (GF := GF) (hG := hG))
    (hID : membership.RaftCluster.ID.spec (GF := GF) (hG := hG))
    (hMID : EtcdServer.MemberID.spec (GF := GF) (hG := hG))
    (hTerm : EtcdServer.Term.spec (GF := GF) (hG := hG))
    (hLead : EtcdServer.Leader.spec (GF := GF) (hG := hG))
    (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (wl : Option KVWl) (c : w64) (F : mvcc.Log)
    (d : KVDep GF) (n : Nat) (tok : Option GoString)
    (L₁ : List EntryModel := []) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E γr ⊢
      kvGetOk s (srvKVAnsM ρ.kv.au s E ρ γr wl c F d n tok L₁) := by
  iintro ⟨#Hpkg, #Hsrv, #Hsrd⟩
  ihave #Hmv : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc $$ []
  · iPkgInit
  ihave #Hmb : isPkgInit (PROP := IProp GF)
      pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.membership $$ []
  · iPkgInit
  ihave ⟨⟨%v, #Hv⟩, #HsrvB⟩ := (isServerReqM_split _ _ _ _).1 $$ Hsrv
  iunfold srvReqFieldsAtM at Hv
  icases Hv with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, #Hmid, #Hlead, #Hcl, #Htr, #Hpeers, -⟩
  iunfold srvPeersOk at Hpeers
  icases Hpeers with ⟨#Hcid, -, -⟩
  iunfold isServerReadM at Hsrd
  icases Hsrd with ⟨%w, #Hw⟩
  iunfold srvReadFieldsAtM at Hw
  icases Hw with ⟨-, -, #Hkvf, #Hkv, %Hkvw, -, -, -, -, -, -, -, #Hterm, ⟨%log₀, #Hl0, -⟩, -, #Hkvi, -⟩
  icases txn.isMvcc_shape hsh w.kv E.γ $$ Hkv with ⟨%Hsh, -⟩
  obtain ⟨kty, kvv, Hkveq, -, -, hRevC, -⟩ := Hsh
  -- (M6b-1) `KV.Rev`/`FirstRev` at a reader token (`revRd_false`)
  replace hRevC := fun γ' Q => hRevC γ' false Q
  simp only [mvcc.api.revRd_false] at hRevC
  ihave Hkv' : □ mvcc.api.isMvcc (interface.mkOk kty kvv) E.γ $$ []
  · rw [← Hkveq]; imodintro; iexact Hkv
  icases Hkv' with #Hkv'
  -- the store invariant and `E.Nx`/`E.Cp`'s instances, in either mode (`srvKVInvsM_kvStoreInv`)
  ihave ⟨#Hks, %Hks2⟩ := srvKVInvsM_kvStoreInv s E γr $$ Hkvi
  obtain ⟨hNxP, hNxT, hCpP, hCpT⟩ := Hks2
  iunfold kvGetOk
  simp only [srvKVAnsM]
  isplitr
  · iintro !> %Φ - HΦ
    wp_apply hKV s w.kv $$ []
    · iframe #
    iapply HΦ
    iexists ⟨kty, kvv⟩
    isplitr
    · ipureintro; exact Hkveq
    iintro !> %Φ' Hrdr HΦ'
    ihave Hau := srvApi.au_read E.Nx E.Cp hP hR E.kv E.γ E.γs log₀ $$ Hks Hl0
    iunfold srvApi.auRead at Hau
    wp_apply (hRevC E.γ _) $$ [$Hkv' $Hrdr $Hau] as %rv ⟨Hrdr, -⟩
    iapply HΦ'
    iexact Hrdr
  isplitr
  · iintro !> %Φ - HΦ
    wp_apply hCl s v.cluster $$ []
    · iframe #
    iapply HΦ
    iexists ⟨go.GoType.PointerType
      go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster.ty, #v.cluster⟩
    isplitr
    · ipureintro; rfl
    iintro !> %Φ' - HΦ'
    wp_apply hID v.cluster v.cid $$ []
    · iframe #
    iapply HΦ'
    itrivial
  isplitr
  · iintro !> %Φ - HΦ
    wp_apply hMID s v.memberID $$ []
    · iframe #
    iapply HΦ
    iexact Hmid
  iunfold raftStatusOk
  isplitr
  · iintro !> %Φ - HΦ
    wp_apply hTerm s $$ []
    · iframe #
    iexact HΦ
  · iintro !> %Φ - HΦ
    wp_apply hLead s $$ []
    · iframe #
      iunfold srvLeadInv
      iunfold srvAtomicU64 at Hlead
      iexact Hlead
    iexact HΦ


/-- **The server's contract in its auth mode, from the server's linked specs** (the auth component's
stage 4; no premise but the server's facts in its mode, the store's range check, `srvAuthLb`, and a
mode other than `.any`), at the parameters `srvKVAnsM ρ.kv.au s E ρ γr wl c F d n tok L₁`. -/
theorem raftKV_of_serverM (hPut : EtcdServer.Put.spec (GF := GF) (hG := hG))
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
    (d : KVDep GF) (n : Nat) (tok : Option GoString)
    (L₁ : List EntryModel := []) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ ⌜E.authMode ≠ .any⌝ ∗
        isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E γr ∗ srvAuthLb s E ⊢
      raftKV s (srvKVAnsM ρ.kv.au s E ρ γr wl c F d n tok L₁) := by
  iintro ⟨#Hpkg, %Hany, #Hsrv, #Hsrd, #Hlb⟩
  iunfold raftKV
  isplitr
  · iapply kvRangeOk_of_serverM hRange s E ρ γr wl c F d n tok L₁; iframe #; ipureintro; exact Hany
  isplitr
  · iapply kvPutOk_of_serverM hPut s E ρ γr wl c F d n tok L₁; iframe #
  isplitr
  · iapply kvDeleteOk_of_serverM hDel s E ρ γr wl c F d n tok L₁; iframe #
  isplitr
  · iapply kvTxnOk_of_serverM hTxn s E ρ γr wl c F d n tok L₁; iframe #; ipureintro; exact Hany
  iapply kvGetOk_of_serverM hKV hsh hP hR hCl hID hMID hTerm hLead s E ρ γr wl c F d n tok L₁; iframe #

/-- A handler's answer under parameters `A'` is one under `A` when `A'`'s answers give `A`'s. -/
theorem kvAnswer_mono (A A' : KVAns GF) (hR : A.revR = A'.revR)
    (hL : ∀ q e, A.passL q e → A'.passL q e)
    (hok : ∀ q resp h r, A'.ok q resp h r ⊢ A.ok q resp h r)
    (herr : ∀ q e, A'.err q e ⊢ A.err q e) (hP : ∀ q m, A'.errP q m → A.errP q m)
    (q : KVReq) (hf resp : Loc) (err : GoInterface) :
    kvAnswer A' q hf resp err ⊢ kvAnswer A q hf resp err := by
  unfold kvAnswer
  rw [hR]
  iintro (⟨%Hok, %h, %r, Hh, Hw, Hrv, Ha⟩ | ⟨He, #Hl, #Hm, Ha⟩)
  · ileft
    isplitr
    · ipureintro; exact Hok
    iexists h, r
    iframe Hh Hw Hrv
    iapply hok $$ Ha
  · iright
    iframe He
    isplitr
    · iintro !> %h
      iapply Hl; ipureintro; exact hL q err h
    isplitr
    · iapply errMsgUnlisted_mono err _ _ (hP q) $$ Hm
    iapply herr $$ Ha

/-- **The server's contract is monotone in its parameters** (the auth component's stage 4): `raftKV`
under `A'` is `raftKV` under `A` when `A`'s calls update to `A'`'s, its requests are `A'`'s, `A'`'s
answers give `A`'s, and the revision readers agree. -/
theorem raftKV_mono (s : Loc) (A A' : KVAns GF) (hR : A.revR = A'.revR)
    (hL : ∀ q e, A.passL q e → A'.passL q e)
    (hcall : ∀ ctx, A.call ctx ⊢ |==> A'.call ctx) (hpre : ∀ q, A.pre q → A'.pre q)
    (hok : ∀ q resp h r, A'.ok q resp h r ⊢ A.ok q resp h r)
    (herr : ∀ q e, A'.err q e ⊢ A.err q e) (hP : ∀ q m, A'.errP q m → A.errP q m) :
    raftKV s A' ⊢ raftKV s A := by
  unfold raftKV
  iintro #⟨Hrg, Hput, Hdel, Htxn, Hget⟩
  isplitr
  · iunfold kvRangeOk
    iunfold kvRangeOk at Hrg
    iintro %ctx %r %o !> %Φ ⟨Hcall, #Hr, %Hok⟩ HΦ
    imod hcall ctx $$ Hcall with Hcall
    iapply Hrg $$ [Hcall]
    · iframe Hcall Hr; ipureintro; exact ⟨Hok.1, hpre _ Hok.2⟩
    inext
    iintro %resp %err Hans
    iapply HΦ
    iapply kvAnswer_mono A A' hR hL hok herr hP $$ Hans
  isplitr
  · iunfold kvPutOk
    iunfold kvPutOk at Hput
    iintro %ctx %r %o !> %Φ ⟨Hcall, #Hr, #HrH, %Hok⟩ HΦ
    imod hcall ctx $$ Hcall with Hcall
    iapply Hput $$ [Hcall]
    · iframe Hcall Hr HrH; ipureintro; exact ⟨Hok.1, hpre _ Hok.2⟩
    inext
    iintro %resp %err Hans
    iapply HΦ
    iapply kvAnswer_mono A A' hR hL hok herr hP $$ Hans
  isplitr
  · iunfold kvDeleteOk
    iunfold kvDeleteOk at Hdel
    iintro %ctx %r %o !> %Φ ⟨Hcall, #Hr, #HrH, %Hok⟩ HΦ
    imod hcall ctx $$ Hcall with Hcall
    iapply Hdel $$ [Hcall]
    · iframe Hcall Hr HrH; ipureintro; exact ⟨Hok.1, hpre _ Hok.2⟩
    inext
    iintro %resp %err Hans
    iapply HΦ
    iapply kvAnswer_mono A A' hR hL hok herr hP $$ Hans
  isplitr
  · iunfold kvTxnOk
    iunfold kvTxnOk at Htxn
    iintro %ctx %r %cs %ts %es %n !> %Φ ⟨Hcall, #Hr, #HrH, %Hok⟩ HΦ
    imod hcall ctx $$ Hcall with Hcall
    iapply Htxn $$ [Hcall]
    · iframe Hcall Hr HrH; ipureintro
      exact ⟨Hok.1, Hok.2.1, Hok.2.2.1, Hok.2.2.2.1, hpre _ Hok.2.2.2.2⟩
    inext
    iintro %resp %err Hans
    iapply HΦ
    iapply kvAnswer_mono A A' hR hL hok herr hP $$ Hans
  iunfold kvGetOk
  iunfold kvGetOk at Hget
  rw [hR]
  iexact Hget


/-- **The off answers from the mode's at auth off** (a bridge; the auth component's stage 5): the
server's contract at `srvKVAnsM false` with no auth bound gives it at the off answers `srvKVAns`
(through `raftKV_mono`: the gated rows dropped, the auth bound `0` free, `authPubLbM_zero`). -/
theorem raftKV_srvKVAnsM_false (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames)
    (wl : Option KVWl) (c : w64) (F : mvcc.Log) (d : KVDep GF) :
    raftKV s (srvKVAnsM false s E ρ γr wl c F d 0 none) ⊢ raftKV s (srvKVAns s E ρ γr wl c F d) :=
  raftKV_mono s _ _ rfl (fun _ _ h => False.elim h)
    (fun ctx => by
      simp only [srvKVAns, srvKVAnsM]
      iintro ⟨Hc, Hrc, Hdep, #HF, #Hpin⟩
      imod kvDepOwnM_of_dep _ s E ρ γr none d $$ Hdep with Hdep
      imod (authPubLbM_zero (GF := GF) E.authMode) with #Hn
      imodintro
      iunfold kvWlIsM
      iframe Hc Hrc Hdep HF Hn Hpin
      iintro !> %h; cases h)
    (fun q h => ⟨h.1, kvDepPreL_of_pre _ _ rfl d q h.2.1, h.2.2⟩)
    (fun q resp h r => by
      cases q with
      | put o => simp only [srvKVAns, srvKVAnsM]; iintro ⟨Hrc, Ha, -⟩; iframe
      | deleteRange o => simp only [srvKVAns, srvKVAnsM]; iintro ⟨Hrc, Ha, -⟩; iframe
      | range o =>
        simp only [srvKVAns, srvKVAnsM]; iintro ⟨Hrc, Hc, Hl, Ha, -⟩; iframe
      | txn cs ts es =>
        simp only [srvKVAns, srvKVAnsM]
        iintro ⟨Hrc, Hl, %t, %ht, H⟩
        iframe Hrc Hl
        iexists t
        isplitr
        · ipureintro; exact ht
        cases hr : txn.txnReadonly t <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · icases H with ⟨H, -⟩; iexact H
        · icases H with ⟨Hc, Ha, -⟩; iframe)
    (fun q e => by
      cases q with
      | put o => simp only [srvKVAns, srvKVAnsM]; iintro ⟨Hrc, Hp, -⟩; iframe
      | txn cs ts es =>
        simp only [srvKVAns, srvKVAnsM]
        iintro ⟨Hrc, Hl, %t, %ht, H⟩
        iframe Hrc Hl
        iexists t
        isplitr
        · ipureintro; exact ht
        cases hr : txn.txnReadonly t <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · icases H with ⟨H, -⟩; iexact H
        · icases H with ⟨H, -⟩; iexact H
      | _ => simp only [srvKVAns, srvKVAnsM] <;>
        first | exact .rfl | (iintro ⟨Hrc, Hc, Hl, -⟩; iframe))
    (fun _ _ _ => trivial)

/-- **The on answers from the mode's at auth on** (a bridge; the auth component's stage 5): the
server's contract at `srvKVAnsM true` gives it at `srvKVAnsOn` (through `raftKV_mono`: the gates
opened at `rfl`). -/
theorem raftKV_srvKVAnsM_true (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames)
    (c : w64) (F : mvcc.Log) (d : KVDep GF) (na : Nat) (tok : Option GoString) :
    raftKV s (srvKVAnsM true s E ρ γr none c F d na tok) ⊢ raftKV s (srvKVAnsOn s E ρ γr c F d na tok) :=
  raftKV_mono s _ _ rfl (fun _ _ h => False.elim h)
    (fun ctx => by
      simp only [srvKVAnsOn, srvKVAnsM]
      iintro ⟨Hc, Hrc, Hdep, #HF, #Hn, #Ht⟩
      imodintro
      iframe Hc Hrc HF Hn
      isplitl [Hdep]
      · iapply (kvDepOwnM_true s E ρ γr tok d).2 $$ Hdep
      isplitr
      · iintro !> -; iexact Ht
      iunfold kvWlIsM; ipureintro; exact ⟨rfl, trivial⟩)
    (fun q h => ⟨h.1, kvDepPreML_of_on _ none d q h.2 (kvReqInWO_none q)⟩)
    (fun q resp h r => by
      cases q with
      | put o =>
        simp only [srvKVAnsOn, srvKVAnsM]
        iintro ⟨Hrc, Ha, Hg⟩; iframe Hrc Ha; iapply Hg; ipureintro; first | rfl | trivial
      | deleteRange o =>
        simp only [srvKVAnsOn, srvKVAnsM]
        iintro ⟨Hrc, Ha, Hg⟩; iframe Hrc Ha; iapply Hg; ipureintro; first | rfl | trivial
      | range o =>
        simp only [srvKVAnsOn, srvKVAnsM]
        iintro ⟨Hrc, Hc, Hl, Ha, Hg⟩; iframe Hrc Hc Hl Ha; iapply Hg; ipureintro; first | rfl | trivial
      | txn cs ts es =>
        simp only [srvKVAnsOn, srvKVAnsM]
        iintro ⟨Hrc, Hl, %t, %ht, H⟩
        iframe Hrc Hl
        iexists t
        isplitr
        · ipureintro; exact ht
        cases hr : txn.txnReadonly t <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · icases H with ⟨Ha, Hg⟩; iframe Ha; iapply Hg; ipureintro; first | rfl | trivial
        · icases H with ⟨Hc, Ha, Hg⟩; iframe Hc Ha; iapply Hg; ipureintro; first | rfl | trivial)
    (fun q e => by
      cases q with
      | put o => simp only [srvKVAnsOn, srvKVAnsM]; iintro ⟨Hrc, Hp, -⟩; iframe
      | txn cs ts es =>
        simp only [srvKVAnsOn, srvKVAnsM]
        iintro ⟨Hrc, Hl, %t, %ht, H⟩
        iframe Hrc Hl
        iexists t
        isplitr
        · ipureintro; exact ht
        cases hr : txn.txnReadonly t <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · icases H with ⟨H, -⟩; iexact H
        · icases H with ⟨H, -⟩; iexact H
      | _ => simp only [srvKVAnsOn, srvKVAnsM] <;>
        first | exact .rfl | (iintro ⟨Hrc, Hc, Hl, -⟩; iframe))
    (fun _ _ _ => trivial)

section monoT
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-! ### O2: monotonicity in the TLS fact (2026-11-23)

The replies' facts are monotone in `T` (`□ (T1 -∗ T2)` turns one at `T1` into one at `T2`), the
callers' updates antitone (an update told the grant at `T2` is one told it at `T1`). -/

open Iris.ProofMode in
theorem hdrBoundT_mono (T1 T2 : IProp GF) (M : auth.AuthMode) (tok : Option GoString)
    (hm : apply.HeaderModel) :
    iprop(□ (T1 -∗ T2)) ∗ hdrBoundT T1 M tok hm ⊢ hdrBoundT T2 M tok hm := by
  unfold hdrBoundT
  iintro ⟨#HT, H⟩
  icases H with (H | (H | H))
  · ileft; iexact H
  · iright; ileft; iexact H
  · iright; iright; iapply HT $$ H

open Iris.ProofMode in
theorem rangeAuthed_mono (T1 T2 : IProp GF) (E : apply.AEnv GF) (γr : ReadNames) (c : w64) (n : Nat)
    (tok : Option GoString) (o : OpFull) :
    iprop(□ (T1 -∗ T2)) ∗ rangeAuthed T1 E γr c n tok o ⊢ rangeAuthed T2 E γr c n tok o := by
  unfold rangeAuthed
  iintro ⟨#HT, %info, %m, %hn, Hc, Hi, Hp, Hf⟩
  iexists info, m
  isplitr
  · ipureintro; exact hn
  iframe Hc Hp Hf
  iapply infoBoundT_mono T1 T2
  iframe HT Hi

open Iris.ProofMode in
theorem txnAuthed_mono (T1 T2 : IProp GF) (E : apply.AEnv GF) (γr : ReadNames) (c : w64) (n : Nat)
    (tok : Option GoString) (t : TxnModel) :
    iprop(□ (T1 -∗ T2)) ∗ txnAuthed T1 E γr c n tok t ⊢ txnAuthed T2 E γr c n tok t := by
  unfold txnAuthed
  iintro ⟨#HT, %info, %m, %hn, Hc, Hi, Hp, Hf⟩
  iexists info, m
  isplitr
  · ipureintro; exact hn
  iframe Hc Hp Hf
  iapply infoBoundT_mono T1 T2
  iframe HT Hi

open Iris.ProofMode in
theorem writeGrantOn_mono (T1 T2 : IProp GF) (E : apply.AEnv GF) (ρ : ReqNames) (tok : Option GoString)
    (rq0 : apply.IRRModel) :
    iprop(□ (T1 -∗ T2)) ∗ writeGrantOn T1 E ρ tok rq0 ⊢ writeGrantOn T2 E ρ tok rq0 := by
  unfold writeGrantOn
  iintro ⟨#HT, %hm, %L, %hg, Hb, Hp⟩
  iexists hm, L
  isplitr
  · ipureintro; exact hg
  iframe Hp
  iapply hdrBoundT_mono T1 T2
  iframe HT Hb

open Iris.ProofMode in
theorem opGrantT_mono (T1 T2 : IProp GF) (E : apply.AEnv GF) (ρ : ReqNames) (tok : Option GoString)
    (op : KVOp) (L₀ : List EntryModel) (σ : KVState) :
    iprop(□ (T1 -∗ T2)) ∗ opGrantT T1 E ρ tok op L₀ σ ⊢ opGrantT T2 E ρ tok op L₀ σ := by
  have hb : ∀ hm, iprop(□ (T1 -∗ T2)) ∗ hdrBoundT T1 E.authMode tok hm ⊢ hdrBoundT T2 E.authMode tok hm :=
    fun hm => hdrBoundT_mono T1 T2 E.authMode tok hm
  cases op with
  | put o => exact writeGrantG_mono_with _ _ _ _ _ σ _ hb
  | deleteRange o => exact writeGrantG_mono_with _ _ _ _ _ σ _ hb
  | leaseGrant id ttl => exact writeGrantG_mono_with _ _ _ _ _ σ _ hb
  | leaseRevoke id => exact writeGrantG_mono_with _ _ _ _ _ σ _ hb
  | txn t =>
    simp only [opGrantT]
    iintro ⟨#HT, %tw, %h, H⟩
    iexists tw
    isplitr
    · ipureintro; exact h
    iapply writeGrantG_mono_with _ _ _ _ _ σ _ hb
    iframe HT H
  | _ => simp only [opGrantT]; iintro -; itrivial

open Iris.ProofMode in
/-- A caller's update told the grant at `T2` is one told it at `T1`. -/
theorem kvOpAuOn_mono (T1 T2 : IProp GF) (E : apply.AEnv GF) (ρ : ReqNames) (tok : Option GoString)
    (op : KVOp) (Q : KVState → IProp GF) :
    iprop(□ (T1 -∗ T2)) ∗ kvOpAuOn T2 E ρ tok op Q ⊢ kvOpAuOn T1 E ρ tok op Q := by
  unfold kvOpAuOn
  iintro ⟨#HT, %G, #Hc, H⟩
  iexists G
  iframe H
  iapply grantConv_pre_with _ (hdrBoundT T2 E.authMode tok) G iprop(□ (T1 -∗ T2))
    (fun hm => hdrBoundT_mono T1 T2 E.authMode tok hm)
  iframe HT Hc

open Iris.ProofMode in
/-- `kvOpAuOn_mono` in the auth mode `on`. -/
theorem kvOpAuM_mono (on : Bool) (T1 T2 : IProp GF) (E : apply.AEnv GF) (ρ : ReqNames)
    (tok : Option GoString) (op : KVOp) (Q : KVState → IProp GF) :
    iprop(□ (T1 -∗ T2)) ∗ kvOpAuM on T2 E ρ tok op Q ⊢ kvOpAuM on T1 E ρ tok op Q := by
  unfold kvOpAuM
  iintro ⟨#HT, %G, #Hc, H⟩
  iexists G
  iframe H
  iapply grantConv_pre_with _ (hdrBoundT T2 E.authMode tok) G iprop(□ (T1 -∗ T2))
    (fun hm => hdrBoundT_mono T1 T2 E.authMode tok hm)
  iframe HT Hc

/-- **Today's update is one** (`G := hdrBoundT …`, the identity conversion; #92 7730059901). -/
theorem kvOpAuOn_intro (T : IProp GF) (E : apply.AEnv GF) (ρ : ReqNames) (tok : Option GoString)
    (op : KVOp) (Q : KVState → IProp GF) :
    (∃ L₀ : List EntryModel, srvReqLogLb ρ.raft L₀ ∗
      kvAu1G ρ.kv (kvOpStep op) (opGrantT T E ρ tok op L₀) Q) ⊢ kvOpAuOn (GF := GF) T E ρ tok op Q := by
  unfold kvOpAuOn
  iintro H
  iexists (hdrBoundT T E.authMode tok)
  isplitr
  · iapply grantConv_refl
  rw [← opGrantT_eq]
  iexact H

theorem kvOpAuM_intro (on : Bool) (T : IProp GF) (E : apply.AEnv GF) (ρ : ReqNames) (tok : Option GoString)
    (op : KVOp) (Q : KVState → IProp GF) :
    (∃ L₀ : List EntryModel, srvReqLogLb ρ.raft L₀ ∗
      kvAu1G ρ.kv (kvOpStep op) (fun σ => iprop(⌜on = true⌝ → opGrantT T E ρ tok op L₀ σ)) Q) ⊢
      kvOpAuM (GF := GF) on T E ρ tok op Q := by
  unfold kvOpAuM
  iintro H
  iexists (hdrBoundT T E.authMode tok)
  isplitr
  · iapply grantConv_refl
  rw [← opGrantT_eq]
  iexact H

/-- **An update under a conversion** (#92 7730059901): one at a binding `G` the token's binding
converts to through `G'` is one at `G'`'s conversion composed. -/
theorem kvOpAuOn_conv (T : IProp GF) (E : apply.AEnv GF) (ρ : ReqNames) (tok : Option GoString)
    (op : KVOp) (Q : KVState → IProp GF) (G : apply.HeaderModel → IProp GF) :
    grantConv (hdrBoundT T E.authMode tok) G ∗
      (∃ L₀ : List EntryModel, srvReqLogLb ρ.raft L₀ ∗ kvAu1G ρ.kv (kvOpStep op) (opGrantG ρ.kv G op L₀) Q) ⊢
      kvOpAuOn (GF := GF) T E ρ tok op Q := by
  unfold kvOpAuOn
  iintro ⟨#Hc, H⟩
  iexists G
  iframe Hc H

end monoT

end proofs

end v3rpc
end EtcdGrove
end Perennial
