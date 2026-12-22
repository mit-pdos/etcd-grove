/- Lean-first (no Rocq counterpart).

# The auth-on table's entries (#84 part 2, AO3; `notes/p2-AO3.md`)

**Trusted text**: what `etcdSvc`'s auth-on arm (`etcdSvcOn`, `S2Interim.lean`) holds. The fifteen entries of an
auth-on view `Γ` (written and proved both ways in AO2, `notes/p2-AO.md`: each entry's `_M`, a caller of the entry
meets the member's spec, and `_D`, the dist axiom's premises give the entry and its reply the axiom's post), and the
view-level vocabulary they are written in, moved here from the `AuthOn*.lean` files with their names and texts
unchanged, declared over `GooseGlobalGS` (heap-free: the table is the same on every machine, `etc/heapfree-check.py`)
and below `S2Interim.lean`, which imports this module for `etcdSvcOn`.

The entries: `KV` `Put`, `Range`, `DeleteRange`, `Txn` (`etcdPutSpecVOn`, `etcdRangeSpecVOn`, `etcdDeleteSpecVOn`,
`etcdTxnSpecVOn`); `Lease` `LeaseGrant`, `LeaseRevoke`, `LeaseLeases` (`etcdLeaseGrantSpecVOn`,
`etcdLeaseRevokeSpecVOn`, `etcdLeaseLeasesSpecVOn`); `Watch` (`watchUpVOn`, `etcdWatchDnVOn`, `etcdWatchSpecVOn`);
`Auth` `Authenticate`, `UserAdd`, `UserGrantRole`, `RoleAdd`, `RoleGrantPermission`, `AuthEnable`
(`etcdAuthenticateSpecV`, `etcdUserAddSpecV`, ...); and (#101 item 6, 2026-12-21) `AuthDisable`, `UserDelete`,
`UserRevokeRole`, `RoleRevokePermission`, `RoleDelete`, `UserChangePassword` (`etcdAuthDisableSpecV`, ...; written here,
their member direction `_M` in `AuthOnAdminV.lean`). Every section below names the file its text came from.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.LoginFresh
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.DistViewDef
public import Proof.go_etcd_io.etcd.server.v3.auth.PasswordOk
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRequest
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.TokLog
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.TokCmt
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ProposeOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ReqOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AdminOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ReadOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LeaseCheck
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AuthTieRead
public import Proof.go_etcd_io.etcd.server.v3.lease.InvLessor
public import Proof.go_etcd_io.etcd.client.v3.KVService
public import Proof.go_etcd_io.etcd.client.v3.KVServiceOn
public import Proof.go_etcd_io.etcd.client.v3.InvLease
public import Proof.go_etcd_io.etcd.client.v3.InvLeaseRead
public import Proof.go_etcd_io.etcd.client.v3.InvAuthConn
public import Proof.go_etcd_io.etcd.client.v3.InvAuthAdmin
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__UserChangePassword
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.InvWatch
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.WatchDnB
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthQueryRpc

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace authon

open Iris Iris.BI Iris.ProofMode Net client go_etcd_io.etcd.api.v3 go_etcd_io.etcd.server.v3.etcdserver

section entries
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [GoGlobalContext]
variable [GoLocalContext] [go.Semantics] [go_etcd_io.etcd.client.v3.Assumptions]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS .hasLC GF]
attribute [local instance] GooseGlobalGS.gooseInvGS

/-! ### From `AuthOnView` -/


/-- **A stamped header's user at the view** (persistent; see the file header): the empty user, or the call's
token is `token` and either the committed log binds it to the header's user at its physical index (`tokCmtV`, #84 T2,
2026-12-15), or it has the simple shape at index `0`
(`WithRoot`'s internal token: a member's own, which no client is given). -/
def hdrBindV (cl : Option Cluster) (tok : Option GoString) (hm : apply.HeaderModel) : IProp GF :=
  iprop(⌜hm.username = (zeroValDef : GoString)⌝ ∨ ∃ token : GoString, ⌜tok = some token⌝ ∗
    (⌜auth.tokShape token ∧ ¬ auth.tokIdxPos token⌝ ∨ tokCmtV cl token hm.username))

instance hdrBindV_persistent (cl : Option Cluster) (tok : Option GoString) (hm : apply.HeaderModel) :
    Persistent (hdrBindV (GF := GF) cl tok hm) := by
  unfold hdrBindV; infer_instance

/-- **`histAu1` at the view** (`ProposeOn.lean`'s text, the requested log's name `γl` in place of a member's
`ServerRaftNames`: `srvReqLogLb γ` is `monoListLbOwn γ.raft.log`, `histAu1_eq_V`; `histAu` is its `□`,
`histAu_eq_V`). Fired at most once: an ordinary resource since #101 item 6 (2026-12-21; until then `histAu`'s
`□ AU`), so a client whose admin calls make one attempt can offer it. -/
def histAuV (γl : GName) (γk : KVNames) (Gb : apply.HeaderModel → IProp GF) (rq₀ : apply.IRRModel)
    (Q : List auth.AuthState → IProp GF) : IProp GF :=
  iprop(AU <{ ∃∃ (hs : List auth.AuthState), authHistView γk hs }> @ (⊤ \ ↑srvRaftN) \ ↑kvN, ∅
    <{ ∃ (hm : apply.HeaderModel) (L : List EntryModel) (e : EntryModel),
         Gb hm ∗ monoListLbOwn γl L ∗ monoListLbOwn γl (L ++ [e]) ∗
         ⌜apply.irrDecode e.data = some (apply.withHeader rq₀ hm) ∧ admStates γk L = hs ∧
          auth.adminOk (hs.getLastD srvAuthSt0)
            (some (auth.authInfoM (apply.principalOf (apply.withHeader rq₀ hm)))) ∧
          authDet (apply.withHeader rq₀ hm) (hs.getLastD srvAuthSt0) ∧
          admStates γk (L ++ [e]) =
            hs ++ [adminNext (apply.withHeader rq₀ hm) (hs.getLastD srvAuthSt0)]⌝ ∗
         authHistView γk (hs ++ [adminNext (apply.withHeader rq₀ hm) (hs.getLastD srvAuthSt0)]),
       COMM □ Q hs }>)


/-- **What an admin call's success tells the caller, at the view** (persistent; `v3rpc.adminReplied` at the
view's names: the requested log `γl` in place of the member's committed one, the publication dropped, the
header bound by `hdrBindV`). -/
def adminRepliedV (γl : GName) (cl : Option Cluster) (γk : KVNames) (tok : Option GoString) (rq : apply.IRRModel)
    (Q : List auth.AuthState → IProp GF) (L₀ : List EntryModel) : IProp GF :=
  iprop(∃ (hm : apply.HeaderModel) (L : List EntryModel),
    ⌜L₀ <+: L ∧ adminDoneM true γk (apply.withHeader rq hm) L⌝ ∗ monoListLbOwn γl L ∗ adminQh γk rq Q hm L ∗
    hdrBindV cl tok hm)

instance adminRepliedV_persistent (γl : GName) (cl : Option Cluster) (γk : KVNames) (tok : Option GoString)
    (rq : apply.IRRModel) (Q : List auth.AuthState → IProp GF) (L₀ : List EntryModel) :
    Persistent (adminRepliedV (GF := GF) γl cl γk tok rq Q L₀) := by
  unfold adminRepliedV adminQh adminPropRes; infer_instance

/-- **What a successful `UserAdd` of `name` tells the caller, at the view** (`v3rpc.userAddReplied`'s). -/
def userAddRepliedV (γl : GName) (cl : Option Cluster) (γk : KVNames) (tok : Option GoString) (name : GoString)
    (Q : List auth.AuthState → IProp GF) (L₀ : List EntryModel) : IProp GF :=
  iprop(∃ um : apply.UserAddModel, ⌜um.name = name ∧ um.noPassword = false ∧ um.pwSure⌝ ∗
    adminRepliedV γl cl γk tok (irrUserAdd um) Q L₀)

instance userAddRepliedV_persistent (γl : GName) (cl : Option Cluster) (γk : KVNames) (tok : Option GoString) (name : GoString)
    (Q : List auth.AuthState → IProp GF) (L₀ : List EntryModel) :
    Persistent (userAddRepliedV (GF := GF) γl cl γk tok name Q L₀) := by
  unfold userAddRepliedV; infer_instance

/-! ### From `AuthOnKVW` -/

instance writeGrantG_persistent (γk : KVNames) (Gb : apply.HeaderModel → IProp GF)
    [∀ hm, Persistent (Gb hm)] (rq₀ : apply.IRRModel) (L₀ : List EntryModel) (σ : KVState) :
    Persistent (writeGrantG γk Gb rq₀ L₀ σ) := by
  unfold writeGrantG; infer_instance

/-! ### From `AuthOnKVW` -/

/-- **A write's reply grant at the view** (`v3rpc.writeGrantOn` at the view's names: the publication dropped, the
header bound by `hdrBindV`). -/
def writeGrantVOn (cl : Option Cluster) (γk : KVNames) (tok : Option GoString) (rq : apply.IRRModel) : IProp GF :=
  iprop(∃ (hm : apply.HeaderModel) (L : List EntryModel),
    ⌜grantedAt γk (apply.withHeader rq hm) L⌝ ∗ hdrBindV cl tok hm)

/-- **A `Put`'s reply at the view** (`putStOkV` without the revision's lower bound, which the auth-on member
does not give). -/
def putStOkVOn (o : OpFull) (Q : KVState → IProp GF) (m : PutRespM) : IProp GF :=
  iprop(∃ σ : KVState, Q σ ∗ ⌜m.hdr.revision = W64 ((σ.rev + 1 : Nat) : Int) ∧
    m.prev = (if o.base.prevKV then (σ.store.lookup o.key).map (KVRec.toKv o.key) else none) ∧
    kvRevFits (σ.rev + 1) ∧ kvLogOk σ ∧ kvLogOk (kvOpStep (.put o) σ) ∧
    ¬ σ.leaseMissing o.leaseID⌝)

/-! ### Why a request was refused (error reasons, 2026-12-22) -/

/-- **A principal's user at the view** (persistent; `hdrBindV` without the empty user): the call's token is `token`,
and either the log binds it to `u`, or it has the simple shape at index `0` (a member's own internal token). -/
def principalBindV (cl : Option Cluster) (tok : Option GoString) (u : GoString) : IProp GF :=
  iprop(∃ token : GoString, ⌜tok = some token⌝ ∗
    (⌜auth.tokShape token ∧ ¬ auth.tokIdxPos token⌝ ∨ tokCmtV cl token u))

instance principalBindV_persistent (cl : Option Cluster) (tok : Option GoString) (u : GoString) :
    Persistent (principalBindV (GF := GF) cl tok u) := by
  unfold principalBindV; infer_instance

/-- **Auth is on at a prefix of the requested log past `L₀`** (persistent). -/
def authOnV (Γ : DistView) (L₀ : List EntryModel) : IProp GF :=
  iprop(∃ L : List EntryModel, monoListLbOwn Γ.kv.rlog L ∗ ⌜L₀ <+: L ∧ (kvAuth Γ.kv L).enabled = true⌝)

instance authOnV_persistent (Γ : DistView) (L₀ : List EntryModel) : Persistent (authOnV (GF := GF) Γ L₀) := by
  unfold authOnV; infer_instance

/-- **The auth store denies the token's principal one of the permissions `ps`** (persistent), with auth on, at states
the requested log's prefixes past `L₀` leave (three: a read's check reads the store's revision, the user and the
permission cache at separate times; a write's apply reads one): `v3rpc.deniedAt`, for the user the call's token is
bound to. -/
def permDeniedV (Γ : DistView) (L₀ : List EntryModel) (tok : Option GoString) (ps : List apply.Perm3) : IProp GF :=
  iprop(∃ (user : GoString) (rv : Nat) (Lr Lu Lc : List EntryModel), principalBindV Γ.cl tok user ∗ authOnV Γ L₀ ∗
    monoListLbOwn Γ.kv.rlog Lr ∗ monoListLbOwn Γ.kv.rlog Lu ∗ monoListLbOwn Γ.kv.rlog Lc ∗
    ⌜L₀ <+: Lr ∧ L₀ <+: Lu ∧ L₀ <+: Lc ∧
      v3rpc.deniedAt (kvAuth Γ.kv Lr) (kvAuth Γ.kv Lu) (kvAuth Γ.kv Lc) user rv ps⌝)

instance permDeniedV_persistent (Γ : DistView) (L₀ : List EntryModel) (tok : Option GoString)
    (ps : List apply.Perm3) : Persistent (permDeniedV (GF := GF) Γ L₀ tok ps) := by
  unfold permDeniedV; infer_instance

/-- **What a refused request's description `d` says** (persistent; the request needs the permissions `ps`): a denial's
(`permissionDeniedDesc`), that the store denies the token's principal one of them; an empty user's (`userEmptyDesc`:
no token was given), that auth is on. Any other description, nothing. -/
def refusalWhyV (Γ : DistView) (L₀ : List EntryModel) (tok : Option GoString) (ps : List apply.Perm3)
    (d : GoString) : IProp GF :=
  iprop((⌜d = go_etcd_io.etcd.cache.v3.permissionDeniedDesc⌝ → permDeniedV Γ L₀ tok ps) ∗
    (⌜d = go_etcd_io.etcd.cache.v3.userEmptyDesc⌝ → authOnV Γ L₀))

instance refusalWhyV_persistent (Γ : DistView) (L₀ : List EntryModel) (tok : Option GoString)
    (ps : List apply.Perm3) (d : GoString) : Persistent (refusalWhyV (GF := GF) Γ L₀ tok ps d) := by
  unfold refusalWhyV; infer_instance

/-! ## The entries -/

/-- **The auth-on `KV/Put` entry of `Γ`** (`client.etcdPutSpecOnWhyW` at the view; the update told C2's grant). A
failure's description says, for a put with no lease, why the request was refused (`refusalWhyV`, past `L₀`). -/
def etcdPutSpecVOn (Γ : DistView) :
    GrpcMd → OpFull → (PutRespM → IProp GF) → (GoString → IProp GF) → IProp GF :=
  fun md (o : OpFull) (Φ : PutRespM → IProp GF) (Ψe : GoString → IProp GF) =>
    iprop(∃ (Q : KVState → IProp GF) (L₀ : List EntryModel), monoListLbOwn Γ.kv.rlog L₀ ∗
      (□ ∀ d, (⌜o.leaseID = W64 0⌝ → refusalWhyV Γ L₀ (auth.mdTokenOf md) (apply.putPerms o) d) -∗ Ψe d) ∗
      ⌜o.leaseID = W64 0 ∨ Γ.kv.lm = .revocable⌝ ∗
      kvAu1G Γ.kv (kvOpStep (.put o))
        (writeGrantG Γ.kv (hdrBindV Γ.cl (auth.mdTokenOf md)) (irrPut o) L₀) Q ∗
      ∀ m : PutRespM, putStOkVOn o Q m -∗
        writeGrantVOn Γ.cl Γ.kv (auth.mdTokenOf md) (irrPut o) -∗ Φ m)

/-- **The auth-on `KV/DeleteRange` entry of `Γ`** (`client.etcdDeleteSpecOnW` at the view; the update told
C2's grant). -/
def etcdDeleteSpecVOn (Γ : DistView) :
    GrpcMd → OpFull → (DelRespM → IProp GF) → (GoString → IProp GF) → IProp GF :=
  fun md (o : OpFull) (Φ : DelRespM → IProp GF) (Ψe : GoString → IProp GF) =>
    iprop((□ ∀ d, Ψe d) ∗ ∃ Q : KVState → IProp GF,
      (∃ L₀ : List EntryModel, monoListLbOwn Γ.kv.rlog L₀ ∗
        kvAu1G Γ.kv (kvOpStep (.deleteRange o))
          (writeGrantG Γ.kv (hdrBindV Γ.cl (auth.mdTokenOf md)) (irrDeleteRange o) L₀) Q) ∗
      ∀ m : DelRespM, delStOkV o Q m -∗
        writeGrantVOn Γ.cl Γ.kv (auth.mdTokenOf md) (irrDeleteRange o) -∗ Φ m)

/-! ### From `AuthOnTxn` -/

/-- **An auth info's user at the view** (`hdrBindV` at a header with the info's user; `v3rpc.infoBoundT` is
`v3rpc.hdrBoundT` there, `infoBoundT_eq`). -/
def infoBindV (cl : Option Cluster) (tok : Option GoString) (info : go_etcd_io.etcd.server.v3.auth.AuthInfo) :
    IProp GF :=
  hdrBindV cl tok ⟨W64 0, info.Username', W64 0⟩

instance infoBindV_persistent (cl : Option Cluster) (tok : Option GoString)
    (info : go_etcd_io.etcd.server.v3.auth.AuthInfo) : Persistent (infoBindV (GF := GF) cl tok info) := by
  unfold infoBindV; infer_instance

/-- **A linearizable read's floor at the view, above the caller's `L₀`** (`authFloorD` without its published
bound, the requested log's name `Γ.kv.rlog` in place of a member's `ServerRaftNames`). -/
def authFloorV (Γ : DistView) (mid : w64) (L₀ : List EntryModel) (m : Nat) : IProp GF :=
  iprop(∃ (L : List EntryModel) (i : Nat), ⌜L₀ <+: L ∧ i ≤ m⌝ ∗
    monoListLbOwn Γ.kv.rlog L ∗ auth.authStateAt (Γ.au mid) i (kvAuth Γ.kv L) ∗
    □ (∀ (E' : CoPset) (j : Nat) (st : auth.AuthState), ⌜authTieReadMask ⊆ E' ∧ i ≤ j⌝ -∗
      auth.authStateAt (Γ.au mid) j st ={E'}=∗
      ∃ L' : List EntryModel, ⌜L₀ <+: L' ∧ st = kvAuth Γ.kv L'⌝ ∗ monoListLbOwn Γ.kv.rlog L'))

instance authFloorV_persistent (Γ : DistView) (mid : w64) (L₀ : List EntryModel) (m : Nat) :
    Persistent (authFloorV (GF := GF) Γ mid L₀ m) := by
  unfold authFloorV; infer_instance

/-- **A read-only transaction's checks at the view** (`v3rpc.txnAuthed` at member `mid`'s auth slot, the info's user
bound by `infoBindV`, the floor above `L₀`). -/
def txnAuthedV (Γ : DistView) (mid : w64) (L₀ : List EntryModel) (tok : Option GoString) (t : TxnModel) :
    IProp GF :=
  iprop(∃ (info : go_etcd_io.etcd.server.v3.auth.AuthInfo) (m : Nat),
    txnClassFrom (.on (Γ.au mid)) m info t ∗ infoBindV Γ.cl tok info ∗
    auth.authPubLbM (.on (Γ.au mid)) m ∗
    (if txn.txnSerializable t then iprop(True) else authFloorV Γ mid L₀ m))

/-- **A transaction's auth facts at the view**: a read-only one's checks, a writing one's grant. -/
def txnAuthVOn (Γ : DistView) (mid : w64) (L₀ : List EntryModel) (tok : Option GoString) (t : TxnModel) :
    IProp GF :=
  if txn.txnReadonly t then txnAuthedV Γ mid L₀ tok t
  else iprop(∃ tw : txn.TxnModelW, ⌜tw.toModel = t⌝ ∗ writeGrantVOn Γ.cl Γ.kv tok (irrTxn tw))

/-- **A `Txn`'s reply at the view** (`txnStOkV` without the writing case's revision lower bound, which the
auth-on member does not give). -/
def txnStOkVOn (t : TxnModel) (Q : KVState → IProp GF) (m : TxnRespM) : IProp GF :=
  iprop(∃ σ : KVState,
    (if txn.txnReadonly t then
      (if txn.txnSerializable t then iprop(True) else iprop(□ Q σ)) else Q σ) ∗
    ⌜m.succeeded = (txn.srvRunTxn (W64 ((σ.rev + 1 : Nat) : Int)) σ.kvs t).1 ∧
      opRespsRel false (t.branch m.succeeded)
        (txn.srvRunTxn (W64 ((σ.rev + 1 : Nat) : Int)) σ.kvs t).2.2 m.resps ∧
      m.hdr.revision = W64 ((if txn.txnReadonly t then σ.rev else
        (σ.commit (txn.srvRunTxn (W64 ((σ.rev + 1 : Nat) : Int)) σ.kvs t).2.1).rev : Nat) : Int) ∧
      kvRevFits σ.rev ∧ kvLogOk σ ∧
      (txn.txnReadonly t = false →
        kvLogOk (σ.commit (txn.srvRunTxn (W64 ((σ.rev + 1 : Nat) : Int)) σ.kvs t).2.1) ∧
        txn.PathsLeaseOk σ.kvs σ.leases.ids (t.branch (txn.txnOk σ.kvs t)))⌝)

/-- The told grant of a writing transaction at the view, for the header binding `Gb`. -/
def txnGrantG (γk : KVNames) (Gb : apply.HeaderModel → IProp GF) (t : TxnModel) (L₀ : List EntryModel)
    (σ : KVState) : IProp GF :=
  iprop(∃ tw : txn.TxnModelW, ⌜tw.toModel = t⌝ ∗ writeGrantG γk Gb (irrTxn tw) L₀ σ)

instance txnGrantG_persistent (γk : KVNames) (Gb : apply.HeaderModel → IProp GF)
    [∀ hm, Persistent (Gb hm)] (t : TxnModel) (L₀ : List EntryModel) (σ : KVState) :
    Persistent (txnGrantG γk Gb t L₀ σ) := by
  unfold txnGrantG; infer_instance

/-! ### From `AuthOnTxn` -/

/-- **The auth-on `KV/Txn` entry of `Γ` at member `mid`** (`client.etcdTxnSpecOnW` at the view; one lower bound
`L₀` of the requested log for the write's C2 grant and the read's floor). -/
def etcdTxnSpecVOn (Γ : DistView) (mid : w64) :
    GrpcMd → TxnModel → (TxnRespM → IProp GF) → (GoString → IProp GF) → IProp GF :=
  fun md (t : TxnModel) (Φ : TxnRespM → IProp GF) (Ψe : GoString → IProp GF) =>
    iprop((□ ∀ d, Ψe d) ∗ ⌜txn.txnReadonly t = true → txnModelIn t⌝ ∗
      ∃ (Q : KVState → IProp GF) (L₀ : List EntryModel), monoListLbOwn Γ.kv.rlog L₀ ∗
      (⌜txn.txnReadonly t = true ∧ Q = fun _ => iprop(True)⌝ ∨
        (⌜txn.txnReadonly t = true ∧ txn.txnSerializable t = false⌝ ∗ kvReadAu Γ.kv Q) ∨
        (⌜txn.txnReadonly t = false ∧ (txn.txnPlain t ∨ (Γ.kv.lm = .revocable ∧ txnPlainL t)) ∧
            txnNestOk t⌝ ∗
          kvAu1G Γ.kv (kvOpStep (.txn t)) (txnGrantG Γ.kv (hdrBindV Γ.cl (auth.mdTokenOf md)) t L₀) Q)) ∗
      ∀ m : TxnRespM, txnStOkVOn t Q m -∗ txnAuthVOn Γ mid L₀ (auth.mdTokenOf md) t -∗ Φ m)

/-! ### From `AuthOnRange` -/

/-- **A range's permission at a committed requested prefix above `L₀`** (`readAuthedD`'s, at the check's user and
revision, `authInfoM info`, with the prefix's lower bound at the view's requested log). -/
def readPermV (Γ : DistView) (L₀ : List EntryModel) (info : go_etcd_io.etcd.server.v3.auth.AuthInfo)
    (o : OpFull) : IProp GF :=
  iprop(∃ (e : GoString) (L : List EntryModel),
    ⌜L₀ <+: L ∧ apply.authEndOf o.base.rangeEnd e ∧
      auth.permitted (kvAuth Γ.kv L) (auth.authInfoM info) o.key e .read⌝ ∗
    monoListLbOwn Γ.kv.rlog L)

instance readPermV_persistent (Γ : DistView) (L₀ : List EntryModel)
    (info : go_etcd_io.etcd.server.v3.auth.AuthInfo) (o : OpFull) :
    Persistent (readPermV (GF := GF) Γ L₀ info o) := by
  unfold readPermV; infer_instance

/-- **A range's check at the view** (`v3rpc.rangeAuthed` at member `mid`'s auth slot, the info's user bound by
`infoBindV`; a linearizable read's floor above `L₀` and its permission at a committed prefix above `L₀`). -/
def rangeAuthedV (Γ : DistView) (mid : w64) (L₀ : List EntryModel) (tok : Option GoString) (o : OpFull) :
    IProp GF :=
  iprop(∃ (info : go_etcd_io.etcd.server.v3.auth.AuthInfo) (m : Nat),
    apply.rangeClassFrom (.on (Γ.au mid)) m info o ∗ infoBindV Γ.cl tok info ∗
    auth.authPubLbM (.on (Γ.au mid)) m ∗
    (if o.base.serializable then iprop(True) else authFloorV Γ mid L₀ m ∗ readPermV Γ L₀ info o))

/-! ## The entry -/

/-- **The auth-on `KV/Range` entry of `Γ` at member `mid`** (`client.etcdRangeSpecOnWhyW` at the view; `L₀` a
lower bound of the requested log for the read's floor). A failure's description says, for a linearizable read, why the
request was refused (`refusalWhyV`, past `L₀`; a serializable read's checks have no floor). -/
def etcdRangeSpecVOn (Γ : DistView) (mid : w64) :
    GrpcMd → OpFull → (RangeRespM → IProp GF) → (GoString → IProp GF) → IProp GF :=
  fun md (o : OpFull) (Φ : RangeRespM → IProp GF) (Ψe : GoString → IProp GF) =>
    iprop(∃ (Q : KVState → IProp GF) (L₀ : List EntryModel), monoListLbOwn Γ.kv.rlog L₀ ∗
      (□ ∀ d, (⌜o.base.serializable = false⌝ →
        refusalWhyV Γ L₀ (auth.mdTokenOf md) [(o.key, o.base.rangeEnd, .read)] d) -∗ Ψe d) ∗
      (⌜Q = fun _ => iprop(True)⌝ ∨ (⌜o.base.serializable = false⌝ ∗ kvReadAu Γ.kv Q)) ∗
      ∀ m : RangeRespM, rangeStOkV Γ.kv o Q m -∗ rangeAuthedV Γ mid L₀ (auth.mdTokenOf md) o -∗ Φ m)

/-! ### From `AuthOnLease` -/

/-- **A passed lease check at the view** (`leaseCheckFrom` at `.on γa`, the principal bound by `principalBindV`). -/
def leaseCheckV (γa : auth.AuthNames) (cl : Option Cluster) (tok : Option GoString) (n : Nat)
    (K : go_etcd_io.etcd.server.v3.auth.AuthInfo → IProp GF) : IProp GF :=
  iprop(auth.enabledVerdictFrom (.on γa) n false ∨
    ∃ info : go_etcd_io.etcd.server.v3.auth.AuthInfo, principalBindV cl tok info.Username' ∗
      (auth.adminVerdictFrom (.on γa) n info GoInterface.nil ∨ K info))

/-! ### From `AuthOnLease` -/

/-- **The auth-on `Lease/LeaseLeases` entry of `Γ` at member `mid`** (`client.etcdLeaseLeasesSpecMdW` at the view; since
#84 7728922654, 2026-12-15, the reply's check only, with no fact at the view's lessor `Γ.ls mid`: a restarted generation
serves it at a fresh lessor). -/
def etcdLeaseLeasesSpecVOn (Γ : DistView) (mid : w64) :
    GrpcMd → Unit → (LeaseLeasesRespM → IProp GF) → (GoString → IProp GF) → IProp GF :=
  fun md (_ : Unit) (Φ : LeaseLeasesRespM → IProp GF) (Ψe : GoString → IProp GF) =>
    iprop((□ ∀ d, Ψe d) ∗ ∃ n : Nat, auth.authPubLbM (.on (Γ.au mid)) n ∗
      ∀ r : LeaseLeasesRespM, ⌜r.ids.Nodup⌝ -∗
        leaseCheckV (Γ.au mid) Γ.cl (auth.mdTokenOf md) n (fun _ => iprop(True)) -∗
        Φ r)

/-- **The auth-on `Lease/LeaseTimeToLive` entry of `Γ` at member `mid`** (`client.etcdLeaseTTLSpecMdW` at the view,
#84 part 2 TTL, 2026-12-07): the reply's lease is the request's; the check passed at the token (with keys, read on every
key the lease holds from `m` on, until #84 7728922654, 2026-12-15: now no fact at the view's lessor); with keys, the
check passed on each key the reply returns. The TTL row's fact is left
out (`R` is not heap-free; `Lease_TimeToLiveOn_dist` claims nothing of TTL or GrantedTTL). -/
def etcdLeaseTTLSpecVOn (Γ : DistView) (mid : w64) :
    GrpcMd → w64 × Bool → (LeaseTTLRespM → IProp GF) → (GoString → IProp GF) → IProp GF :=
  fun md (req : w64 × Bool) (Φ : LeaseTTLRespM → IProp GF) (Ψe : GoString → IProp GF) =>
    iprop((□ ∀ d, Ψe d) ∗ ∃ n : Nat, auth.authPubLbM (.on (Γ.au mid)) n ∗
      ∀ r : LeaseTTLRespM, ⌜r.id = req.1⌝ -∗
        leaseCheckV (Γ.au mid) Γ.cl (auth.mdTokenOf md) n (fun _ => iprop(True)) -∗
        (if req.2 then leaseCheckV (Γ.au mid) Γ.cl (auth.mdTokenOf md) n
            (fun info => [∗list] k ∈ r.keys,
              auth.permVerdictFrom (.on (Γ.au mid)) n info k [] .read GoInterface.nil)
         else iprop(True)) -∗
        Φ r)

/-! ### From `AuthOnLeaseW` -/

/-- **The auth-on `Lease/LeaseGrant` entry of `Γ` at member `mid`** (`client.etcdLeaseGrantSpecOnW` at the view;
the update told C2's grant at whichever id the member fixes; since #84 7728922654, 2026-12-15, no `leaseLiveFrom`/
`leaseReqIs` at the view's lessor `Γ.ls mid`). -/
def etcdLeaseGrantSpecVOn (Γ : DistView) (mid : w64) :
    GrpcMd → w64 × w64 → (LeaseGrantRespM → IProp GF) → (GoString → IProp GF) → IProp GF :=
  fun md (req : w64 × w64) (Φ : LeaseGrantRespM → IProp GF) (Ψe : GoString → IProp GF) =>
    iprop((□ ∀ d, Ψe d) ∗ ⌜req.2 = W64 0⌝ ∗ ∃ n : Nat, auth.authPubLbM (.on (Γ.au mid)) n ∗
      ∃ (Q : w64 → KVState → IProp GF) (L₀ : List EntryModel), monoListLbOwn Γ.kv.rlog L₀ ∗
      (∀ id : w64, kvAu1G Γ.kv (kvOpStep (.leaseGrant id req.1))
        (writeGrantG Γ.kv (hdrBindV Γ.cl (auth.mdTokenOf md)) (irrLeaseGrant id req.1) L₀) (Q id)) ∗
      ∀ m : LeaseGrantRespM, ⌜m.id ≠ W64 0⌝ -∗
        (∃ σ : KVState, Q m.id σ) -∗
        leaseCheckV (Γ.au mid) Γ.cl (auth.mdTokenOf md) n (fun _ => iprop(True)) -∗
        Φ m)

/-- **The auth-on `Lease/LeaseRevoke` entry of `Γ` at member `mid`** (`client.etcdLeaseRevokeSpecOnW` at the view;
the update told C2's grant). -/
def etcdLeaseRevokeSpecVOn (Γ : DistView) (mid : w64) :
    GrpcMd → w64 → (LeaseRevokeRespM → IProp GF) → (GoString → IProp GF) → IProp GF :=
  fun md (id : w64) (Φ : LeaseRevokeRespM → IProp GF) (Ψe : GoString → IProp GF) =>
    iprop((□ ∀ d, Ψe d) ∗ ∃ n : Nat, auth.authPubLbM (.on (Γ.au mid)) n ∗
      ∃ (Q : KVState → IProp GF) (L₀ : List EntryModel), monoListLbOwn Γ.kv.rlog L₀ ∗
      kvAu1G Γ.kv (kvOpStep (.leaseRevoke id))
        (writeGrantG Γ.kv (hdrBindV Γ.cl (auth.mdTokenOf md)) (irrLeaseRevoke id) L₀) Q ∗
      ∀ m : LeaseRevokeRespM, (∃ σ : KVState, ⌜id ∈ σ.leases.ids⌝ ∗ Q σ) -∗
        leaseCheckV (Γ.au mid) Γ.cl (auth.mdTokenOf md) n (fun _ => iprop(True)) -∗
        Φ m)

/-! ### From `AuthOnAuthn` -/

/-- **`Authenticate` at member `mid`, auth on** (#84 part 2 (a3)): `client.etcdAuthenticateSpecWMd` at the member's
names `Γ.au mid`, the token's issue replaced by its binding in the committed log at its physical index (`tokCmtV Γ.cl`,
#84 T2, 2026-12-15; until then `tokLogD` over the requested log, false of Go after an election) and the store's check
by its heap-free content (`passwordOkV`). In `etcdSvcOn`.
AO2's entry (a reply's binding, every error allowed with no content) was refuted as a table entry
(`notes/axiom-review/p2-AO3.md`); this one adds the store's check on success (`passwordOkV`, `passwordChecked … nil`'s content) and the error
clause at `ErrAuthNotEnabled`'s description (`authNotEnabledDesc` only under `enabledVerdict … false`).
(#101 item 6, 2026-12-21) The caller holds a lower bound `L₀` of the requested log; a reply, and the description
`authNotEnabledDesc`, each also say that the login was good at a requested log extending it (`loginFreshV`).
(#101 item 6, 2026-12-22) No error is a denial or an empty user (`authnNeverDescs`). -/
def etcdAuthenticateSpecV (Γ : DistView) (mid : w64) :
    GrpcMd → GoString × GoString → (GoString → IProp GF) → (GoString → IProp GF) → IProp GF :=
  fun _md m Φ Ψe => iprop(∃ L₀ : List EntryModel, monoListLbOwn Γ.kv.rlog L₀ ∗
    (□ ∀ d, ⌜d ∉ authnNeverDescs⌝ -∗ (⌜d = go_etcd_io.etcd.cache.v3.authNotEnabledDesc⌝ -∗
        auth.enabledVerdict (.on (Γ.au mid)) false ∗ loginFreshV Γ L₀ m.1 m.2) -∗ Ψe d) ∗
    ∀ t, tokCmtV Γ.cl t m.1 -∗ (∃ rev : w64, passwordOkV (Γ.au mid) m.1 rev) -∗
      loginFreshV Γ L₀ m.1 m.2 -∗ Φ t)

/-! ### From `AuthOnAdminV` -/

/-- **The auth-on `Auth/UserAdd` entry of `Γ`** (`v3rpc.etcdUserAddSpecW` at the view). The
update is back unspent after a refusal (`adminErrBack`), as `etcdRoleAddSpecV`'s. -/
def etcdUserAddSpecV (Γ : DistView) :
    GrpcMd → UserAddW → (Unit → IProp GF) → (GoString → IProp GF) → IProp GF :=
  fun md (m : UserAddW) (Φ : Unit → IProp GF) (Ψe : GoString → IProp GF) =>
    iprop(∃ (Q : List auth.AuthState → IProp GF) (L₀ : List EntryModel) (U : IProp GF), ⌜m.name.length ≤ backend.maxKeySize⌝ ∗
      monoListLbOwn Γ.kv.rlog L₀ ∗
      U ∗ □ (U -∗ ∀ um : apply.UserAddModel, ⌜um.name = m.name ∧ um.noPassword = false ∧ um.pwSure⌝ →
        histAuV Γ.kv.rlog Γ.kv (hdrBindV Γ.cl (auth.mdTokenOf md)) (irrUserAdd um) Q) ∗
      ((userAddRepliedV Γ.kv.rlog Γ.cl Γ.kv (auth.mdTokenOf md) m.name Q L₀ -∗ Φ ()) ∧
        adminErrBack U Ψe))

/-- **The auth-on `Auth/UserGrantRole` entry of `Γ`** (`v3rpc.etcdUserGrantRoleSpecW` at the view), in
`etcdRoleAddSpecV`'s form: the caller's fire-once update back unspent after a refusal (`adminErrBack`). -/
def etcdUserGrantRoleSpecV (Γ : DistView) :
    GrpcMd → GoString × GoString → (Unit → IProp GF) → (GoString → IProp GF) → IProp GF :=
  fun md (ur : GoString × GoString) (Φ : Unit → IProp GF) (Ψe : GoString → IProp GF) =>
    iprop(∃ (Q : List auth.AuthState → IProp GF) (L₀ : List EntryModel) (U : IProp GF), ⌜ur.1.length ≤ backend.maxKeySize⌝ ∗
      monoListLbOwn Γ.kv.rlog L₀ ∗ U ∗ □ (U -∗ histAuV Γ.kv.rlog Γ.kv (hdrBindV Γ.cl (auth.mdTokenOf md)) (irrUserGrantRole ur.1 ur.2) Q) ∗
      ((adminRepliedV Γ.kv.rlog Γ.cl Γ.kv (auth.mdTokenOf md) (irrUserGrantRole ur.1 ur.2) Q L₀ -∗ Φ ()) ∧
        adminErrBack U Ψe))

/-- **The auth-on `Auth/RoleAdd` entry of `Γ`** (`v3rpc.etcdRoleAddSpecW` at the view): the caller's fire-once
update as a resource `U` of its own that gives it (as the member's: a caller whose update is not bound to one attempt's
token gets that one back, and may send the call again with another token), and its two outcomes (`∧`): the reply, or an error, with the update back unspent if the error's description
is a refusal (`adminErrBack`; #101 item 6, 2026-12-22). -/
def etcdRoleAddSpecV (Γ : DistView) :
    GrpcMd → GoString → (Unit → IProp GF) → (GoString → IProp GF) → IProp GF :=
  fun md (name : GoString) (Φ : Unit → IProp GF) (Ψe : GoString → IProp GF) =>
    iprop(∃ (Q : List auth.AuthState → IProp GF) (L₀ : List EntryModel) (U : IProp GF), ⌜name.length ≤ backend.maxKeySize⌝ ∗
      monoListLbOwn Γ.kv.rlog L₀ ∗ U ∗ □ (U -∗ histAuV Γ.kv.rlog Γ.kv (hdrBindV Γ.cl (auth.mdTokenOf md)) (irrRoleAdd name) Q) ∗
      ((adminRepliedV Γ.kv.rlog Γ.cl Γ.kv (auth.mdTokenOf md) (irrRoleAdd name) Q L₀ -∗ Φ ()) ∧
        adminErrBack U Ψe))

/-- **The auth-on `Auth/RoleGrantPermission` entry of `Γ`** (`v3rpc.etcdRoleGrantPermissionSpecW` at the view), in
`etcdRoleAddSpecV`'s form: the caller's fire-once update back unspent after a refusal (`adminErrBack`). -/
def etcdRoleGrantPermissionSpecV (Γ : DistView) :
    GrpcMd → GoString × auth.PermW → (Unit → IProp GF) → (GoString → IProp GF) → IProp GF :=
  fun md (nw : GoString × auth.PermW) (Φ : Unit → IProp GF) (Ψe : GoString → IProp GF) =>
    iprop(∃ (Q : List auth.AuthState → IProp GF) (L₀ : List EntryModel) (U : IProp GF), ⌜nw.1.length ≤ backend.maxKeySize⌝ ∗
      monoListLbOwn Γ.kv.rlog L₀ ∗ U ∗ □ (U -∗ histAuV Γ.kv.rlog Γ.kv (hdrBindV Γ.cl (auth.mdTokenOf md)) (irrRoleGrantPermission nw.1 (some nw.2)) Q) ∗
      ((adminRepliedV Γ.kv.rlog Γ.cl Γ.kv (auth.mdTokenOf md) (irrRoleGrantPermission nw.1 (some nw.2)) Q L₀ -∗ Φ ()) ∧
        adminErrBack U Ψe))

/-- **The auth-on `Auth/AuthEnable` entry of `Γ`** (`v3rpc.etcdAuthEnableSpecW` at the view), in
`etcdRoleAddSpecV`'s form: the caller's fire-once update back unspent after a refusal (`adminErrBack`). -/
def etcdAuthEnableSpecV (Γ : DistView) :
    GrpcMd → Unit → (Unit → IProp GF) → (GoString → IProp GF) → IProp GF :=
  fun md (_ : Unit) (Φ : Unit → IProp GF) (Ψe : GoString → IProp GF) =>
    iprop(∃ (Q : List auth.AuthState → IProp GF) (L₀ : List EntryModel) (U : IProp GF),
      monoListLbOwn Γ.kv.rlog L₀ ∗ U ∗ □ (U -∗ histAuV Γ.kv.rlog Γ.kv (hdrBindV Γ.cl (auth.mdTokenOf md)) irrAuthEnable Q) ∗
      ((adminRepliedV Γ.kv.rlog Γ.cl Γ.kv (auth.mdTokenOf md) irrAuthEnable Q L₀ -∗ Φ ()) ∧
        adminErrBack U Ψe))

/-! ### #101 item 6: the six further admin entries (the `authAdmin` workload)

Each the member's `v3rpc.etcd<X>SpecW` (`AuthService.lean`) at the view, as `etcdRoleAddSpecV`: at the request's wire
content `m` (`client/v3/InvAuthAdmin.lean`'s models), any reply content `c`. -/

/-- **The auth-on `Auth/AuthDisable` entry of `Γ`** (#101 item 6; `v3rpc.etcdAuthDisableSpecW` at the view), in
`etcdRoleAddSpecV`'s form: the caller's fire-once update back unspent after a refusal (`adminErrBack`). -/
def etcdAuthDisableSpecV (Γ : DistView) :
    GrpcMd → EtcdPb.AuthDisableReqC → (EtcdPb.AuthDisableRespC → IProp GF) → (GoString → IProp GF) → IProp GF :=
  fun md (_m : EtcdPb.AuthDisableReqC) (Φ : EtcdPb.AuthDisableRespC → IProp GF) (Ψe : GoString → IProp GF) =>
    iprop(∃ (Q : List auth.AuthState → IProp GF) (L₀ : List EntryModel) (U : IProp GF),
      monoListLbOwn Γ.kv.rlog L₀ ∗ U ∗ □ (U -∗ histAuV Γ.kv.rlog Γ.kv (hdrBindV Γ.cl (auth.mdTokenOf md)) irrAuthDisable Q) ∗
      ((∀ c : EtcdPb.AuthDisableRespC, adminRepliedV Γ.kv.rlog Γ.cl Γ.kv (auth.mdTokenOf md) irrAuthDisable Q L₀ -∗ Φ c) ∧
        adminErrBack U Ψe))

/-- **The auth-on `Auth/UserDelete` entry of `Γ`** (#101 item 6; `v3rpc.etcdUserDeleteSpecW` at the view), in
`etcdRoleAddSpecV`'s form: the caller's fire-once update back unspent after a refusal (`adminErrBack`). -/
def etcdUserDeleteSpecV (Γ : DistView) :
    GrpcMd → EtcdPb.AuthUserDeleteReqC → (EtcdPb.AuthUserDeleteRespC → IProp GF) → (GoString → IProp GF) → IProp GF :=
  fun md (m : EtcdPb.AuthUserDeleteReqC) (Φ : EtcdPb.AuthUserDeleteRespC → IProp GF) (Ψe : GoString → IProp GF) =>
    iprop(∃ (Q : List auth.AuthState → IProp GF) (L₀ : List EntryModel) (U : IProp GF),
      monoListLbOwn Γ.kv.rlog L₀ ∗ U ∗ □ (U -∗ histAuV Γ.kv.rlog Γ.kv (hdrBindV Γ.cl (auth.mdTokenOf md)) (irrUserDelete m.name) Q) ∗
      ((∀ c : EtcdPb.AuthUserDeleteRespC, adminRepliedV Γ.kv.rlog Γ.cl Γ.kv (auth.mdTokenOf md) (irrUserDelete m.name) Q L₀ -∗ Φ c) ∧
        adminErrBack U Ψe))

/-- **The auth-on `Auth/UserRevokeRole` entry of `Γ`** (#101 item 6; `v3rpc.etcdUserRevokeRoleSpecW` at the view), in
`etcdRoleAddSpecV`'s form: the caller's fire-once update back unspent after a refusal (`adminErrBack`). -/
def etcdUserRevokeRoleSpecV (Γ : DistView) :
    GrpcMd → EtcdPb.AuthUserRevokeRoleReqC → (EtcdPb.AuthUserRevokeRoleRespC → IProp GF) → (GoString → IProp GF) → IProp GF :=
  fun md (m : EtcdPb.AuthUserRevokeRoleReqC) (Φ : EtcdPb.AuthUserRevokeRoleRespC → IProp GF) (Ψe : GoString → IProp GF) =>
    iprop(∃ (Q : List auth.AuthState → IProp GF) (L₀ : List EntryModel) (U : IProp GF),
      monoListLbOwn Γ.kv.rlog L₀ ∗ U ∗ □ (U -∗ histAuV Γ.kv.rlog Γ.kv (hdrBindV Γ.cl (auth.mdTokenOf md)) (irrUserRevokeRole m.name m.role) Q) ∗
      ((∀ c : EtcdPb.AuthUserRevokeRoleRespC, adminRepliedV Γ.kv.rlog Γ.cl Γ.kv (auth.mdTokenOf md) (irrUserRevokeRole m.name m.role) Q L₀ -∗ Φ c) ∧
        adminErrBack U Ψe))

/-- **The auth-on `Auth/RoleRevokePermission` entry of `Γ`** (#101 item 6; `v3rpc.etcdRoleRevokePermissionSpecW` at the view), in
`etcdRoleAddSpecV`'s form: the caller's fire-once update back unspent after a refusal (`adminErrBack`). -/
def etcdRoleRevokePermissionSpecV (Γ : DistView) :
    GrpcMd → EtcdPb.AuthRoleRevokePermissionReqC → (EtcdPb.AuthRoleRevokePermissionRespC → IProp GF) → (GoString → IProp GF) → IProp GF :=
  fun md (m : EtcdPb.AuthRoleRevokePermissionReqC) (Φ : EtcdPb.AuthRoleRevokePermissionRespC → IProp GF) (Ψe : GoString → IProp GF) =>
    iprop(∃ (Q : List auth.AuthState → IProp GF) (L₀ : List EntryModel) (U : IProp GF),
      monoListLbOwn Γ.kv.rlog L₀ ∗ U ∗ □ (U -∗ histAuV Γ.kv.rlog Γ.kv (hdrBindV Γ.cl (auth.mdTokenOf md)) (irrRoleRevokePermission m.role m.key m.rangeEnd) Q) ∗
      ((∀ c : EtcdPb.AuthRoleRevokePermissionRespC, adminRepliedV Γ.kv.rlog Γ.cl Γ.kv (auth.mdTokenOf md) (irrRoleRevokePermission m.role m.key m.rangeEnd) Q L₀ -∗ Φ c) ∧
        adminErrBack U Ψe))

/-- **The auth-on `Auth/RoleDelete` entry of `Γ`** (#101 item 6; `v3rpc.etcdRoleDeleteSpecW` at the view), in
`etcdRoleAddSpecV`'s form: the caller's fire-once update back unspent after a refusal (`adminErrBack`). -/
def etcdRoleDeleteSpecV (Γ : DistView) :
    GrpcMd → EtcdPb.AuthRoleDeleteReqC → (EtcdPb.AuthRoleDeleteRespC → IProp GF) → (GoString → IProp GF) → IProp GF :=
  fun md (m : EtcdPb.AuthRoleDeleteReqC) (Φ : EtcdPb.AuthRoleDeleteRespC → IProp GF) (Ψe : GoString → IProp GF) =>
    iprop(∃ (Q : List auth.AuthState → IProp GF) (L₀ : List EntryModel) (U : IProp GF),
      monoListLbOwn Γ.kv.rlog L₀ ∗ U ∗ □ (U -∗ histAuV Γ.kv.rlog Γ.kv (hdrBindV Γ.cl (auth.mdTokenOf md)) (irrRoleDelete m.role) Q) ∗
      ((∀ c : EtcdPb.AuthRoleDeleteRespC, adminRepliedV Γ.kv.rlog Γ.cl Γ.kv (auth.mdTokenOf md) (irrRoleDelete m.role) Q L₀ -∗ Φ c) ∧
        adminErrBack U Ψe))

/-- **What a successful `UserChangePassword` of the wire request `m` tells the caller, at the view** (#101 item 6;
`v3rpc.changePwReplied`'s). -/
def changePwRepliedV (γl : GName) (cl : Option Cluster) (γk : KVNames) (tok : Option GoString)
    (m : EtcdPb.AuthUserChangePasswordReqC) (Q : List auth.AuthState → IProp GF) (L₀ : List EntryModel) :
    IProp GF :=
  iprop(∃ cm : apply.ChangePasswordModel, ⌜changePwProposed m.name m.password m.hashedPassword cm⌝ ∗
    adminRepliedV γl cl γk tok (irrUserChangePassword cm) Q L₀)

/-- **The auth-on `Auth/UserChangePassword` entry of `Γ`** (#101 item 6; `v3rpc.etcdUserChangePasswordSpecW` at the
view): the update for every request the member may propose from `m` (`changePwProposed`), the reply for one.
The update is back unspent after a refusal (`adminErrBack`), as `etcdRoleAddSpecV`'s. -/
def etcdUserChangePasswordSpecV (Γ : DistView) :
    GrpcMd → EtcdPb.AuthUserChangePasswordReqC → (EtcdPb.AuthUserChangePasswordRespC → IProp GF) →
      (GoString → IProp GF) → IProp GF :=
  fun md (m : EtcdPb.AuthUserChangePasswordReqC) (Φ : EtcdPb.AuthUserChangePasswordRespC → IProp GF)
      (Ψe : GoString → IProp GF) =>
    iprop(∃ (Q : List auth.AuthState → IProp GF) (L₀ : List EntryModel) (U : IProp GF),
      monoListLbOwn Γ.kv.rlog L₀ ∗
      U ∗ □ (U -∗ ∀ cm : apply.ChangePasswordModel, ⌜changePwProposed m.name m.password m.hashedPassword cm⌝ →
        histAuV Γ.kv.rlog Γ.kv (hdrBindV Γ.cl (auth.mdTokenOf md)) (irrUserChangePassword cm) Q) ∗
      ((∀ c : EtcdPb.AuthUserChangePasswordRespC,
        changePwRepliedV Γ.kv.rlog Γ.cl Γ.kv (auth.mdTokenOf md) m Q L₀ -∗ Φ c) ∧
        adminErrBack U Ψe))

/-! ### #102 item 5: the five auth queries -/

/-- **What the answer `a` to the query `q` tells the caller, at the view** (persistent; `v3rpc.queryReplied` at the
view's names): `a` is the answer of the auth state after a requested prefix `L` above the caller's `L₀`, to a user the
call's token `tok` is bound to. -/
def queryRepliedV (γl : GName) (cl : Option Cluster) (γk : KVNames) (tok : Option GoString) (q : auth.AuthQuery)
    (a : q.Ans) (L₀ : List EntryModel) : IProp GF :=
  iprop(∃ (hm : apply.HeaderModel) (L : List EntryModel),
    ⌜L₀ <+: L ∧ auth.authQueryAns (kvAuth γk L) hm.username q a⌝ ∗ monoListLbOwn γl L ∗ hdrBindV cl tok hm)

instance queryRepliedV_persistent (γl : GName) (cl : Option Cluster) (γk : KVNames) (tok : Option GoString)
    (q : auth.AuthQuery) (a : q.Ans) (L₀ : List EntryModel) :
    Persistent (queryRepliedV (GF := GF) γl cl γk tok q a L₀) := by
  unfold queryRepliedV; infer_instance

/-- **The auth-on entry of `Γ` for an auth query** (`v3rpc.etcdAuthQuerySpecW` at the view): the caller gives a lower
bound of the requested log and is told the reply's content is an answer above it. -/
def etcdAuthQuerySpecV {ReqC RespC : Type} (R : AuthQueryRpc ReqC RespC) (Γ : DistView) :
    GrpcMd → ReqC → (RespC → IProp GF) → (GoString → IProp GF) → IProp GF :=
  fun md m Φ Ψe =>
    iprop((□ ∀ d, Ψe d) ∗ ∃ L₀ : List EntryModel, monoListLbOwn Γ.kv.rlog L₀ ∗
      (∀ c : RespC, queryRepliedV Γ.kv.rlog Γ.cl Γ.kv (auth.mdTokenOf md) (R.q m) (R.ans m c) L₀ -∗ Φ c))

/-! ### From `AuthOnWatch` -/

/-- **A member's watch server `R` and facts `W`, bound to an auth-on view** (persistent): `watchSrvAtV Γ.kv mid R W`
with the member's auth mode, and its tag's, `.on (Γ.au mid)`. The persistence law stays (see the file header). (#92 watchdist,
2026-12-10) With `watchSrvAtV`'s certified-log laws (`txn.NoDupKeysPerRev` among them, the fork's `checkIntervals`
fix's) and the stream's list `W.nlog` (see `watchSrvAtV`). -/
def watchSrvAtVOn (Γ : DistView) (mid : w64) (R : v3rpc.WSrv GF) (W : v3rpc.SrvW GF) : IProp GF :=
  iprop(⌜R.mid = mid ∧ R.E.authMode = .on (Γ.au mid)⌝ ∗ auth.modeTag R.tag (.on (Γ.au mid)) ∗
    (□ ∀ (L : mvcc.Log) (Q : KVState → IProp GF), □ W.histLb L -∗
      □ (AU <{ ∃∃ (σ : KVState), etcdKV Γ.kv σ }> @ (⊤ \ ↑srvRaftN) \ ↑kvN, ∅
        <{ etcdKV Γ.kv σ ∗ ⌜kvRoom σ⌝, COMM □ Q σ }>) -∗
      |={⊤}=> ∃ (C : mvcc.Log) (lt : LeaseTable), □ Q (kvStateOf C lt) ∗ ⌜L <+: C⌝) ∗
    (□ ∀ c : Int, W.crevOk c -∗ ⌜c = -1⌝ ∨ kvCmpPermit Γ.kv c) ∗
    (□ ∀ L : mvcc.Log, W.histLb L -∗ □ W.histLb L) ∗
    (□ ∀ (L L' : mvcc.Log), ⌜L' <+: L⌝ -∗ W.histLb L -∗ W.histLb L') ∗
    (□ ∀ L : mvcc.Log, W.histLb L -∗ ⌜mvcc.LogWf' L ∧ L.length < 2 ^ 63 ∧ txn.LogSmall L ∧
      mvcc.LogPutsLe etcdKeyMax L ∧ txn.NoDupKeysPerRev L⌝) ∗
    (□ ∀ c : Int, W.crevOk c -∗ □ W.crevOk c) ∗
    (□ ∀ L : mvcc.Log, W.histLb L -∗ monoListLbOwn W.nlog L))

instance watchSrvAtVOn_persistent (Γ : DistView) (mid : w64) (R : v3rpc.WSrv GF) (W : v3rpc.SrvW GF) :
    Persistent (watchSrvAtVOn Γ mid R W) := by
  unfold watchSrvAtVOn; infer_instance

/-- **The client's content of a watch request, auth on** (`v3rpc.watchUp` at an auth-on member `mid`): the request
restricted, and a create's bound published at the member's auth names. -/
def watchUpVOn (Γ : DistView) (mid : w64) (_i : Nat) (m : v3rpc.WatchReqM) : IProp GF :=
  iprop(⌜v3rpc.watchReqOk m⌝ ∗ (match m with
    | .create c => □ auth.authPubLbM (.on (Γ.au mid)) c.bound
    | _ => iprop(True)))

/-- **The server's content of the `j`-th response `m` of a watch stream `γs`, auth on** (not persistent): a member
`mid`'s response content at its server bound to the view (`watchSrvAtVOn`), at a TLS fact `tls` the member refutes,
with a created response's principal bound at the view (`v3rpc.watchDnB` at `infoBindV Γ.cl` of the stream's token:
the committed log binds it at its physical index, or it is `WithRoot`'s index-0 token, or the user is empty).
(#84 T1, 2026-12-15, #92 7728983590: until then `v3rpc.watchDnT` at the member's mode's issued tokens, with
`memberWV (tls R.s) Γ mid`, R1 over every issued token at the filler-free requested log, false of Go.) -/
def etcdWatchDnVOn (Γ : DistView) (mid : w64) (md : GrpcMd) (γs : StreamNames) (j : Nat)
    (m : v3rpc.WatchRespM) : IProp GF :=
  iprop(∃ (R : v3rpc.WSrv GF) (W : v3rpc.SrvW GF) (tls : Loc → IProp GF),
    watchSrvAtVOn Γ mid R W ∗ □ (tls R.s -∗ False) ∗
    v3rpc.watchDnB (fun info => infoBindV Γ.cl (auth.mdTokenOf md) info) γs R W j m)

/-- **What a client learns of a watch stream, auth on** (persistent): every response's content gives
`etcdWatchDnVOn`. -/
def etcdWatchSpecVOn (Γ : DistView) (mid : w64) (md : GrpcMd) (γs : StreamNames)
    (Dn : Nat → v3rpc.WatchRespM → IProp GF) : IProp GF :=
  iprop(□ ∀ (j : Nat) (m : v3rpc.WatchRespM), Dn j m -∗ etcdWatchDnVOn Γ mid md γs j m)

instance etcdWatchSpecVOn_persistent (Γ : DistView) (mid : w64) (md : GrpcMd) (γs : StreamNames)
    (Dn : Nat → v3rpc.WatchRespM → IProp GF) : Persistent (etcdWatchSpecVOn Γ mid md γs Dn) := by
  unfold etcdWatchSpecVOn; infer_instance



/-- The entry's specification holds of every stream at its own content (`grpcStreamSvcAt`'s first condition). -/
theorem etcdWatchSpecVOn_own (Γ : DistView) (mid : w64) :
    ⊢ (□ ∀ (md : GrpcMd) (γs : StreamNames),
      etcdWatchSpecVOn (GF := GF) Γ mid md γs (etcdWatchDnVOn Γ mid md γs) : IProp GF) := by
  iintro !> %md %γs
  unfold etcdWatchSpecVOn
  iintro !> %j %m H
  iexact H

end entries

end authon
end etcd_dist
end EtcdGrove
end Perennial
