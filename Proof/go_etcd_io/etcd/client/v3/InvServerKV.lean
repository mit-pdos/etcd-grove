/-
**The clients' `KV` contracts of a real `*kv` over a connection to etcd's server: the shared
part** (the vertical slice's unit V2b, 2026-10-14; `notes/decisions.md`, "The client contracts
derived: certified floors; the restrictions"). Lean-first, no Rocq counterpart.

The clients state their `KV` contracts (`isEtcdKVTodo`, `isEtcdPutKVTodo`, ...,
`cache/v3/InvEtcdTxn.lean`) over the clients' model `EtcdModel GF`; the server's instance is
`v3rpc.etcdModelOfServer E`. A `*kv` (`kvObjAt api addr`, what `NewKV` returns over a connection
to the server at `addr`, whose KV methods are registered with etcd's specs: `etcd_kv_served`)
meets them at that instance (`ServerKVPut.lean`, `ServerKVGet.lean`, `ServerKVTxn.lean`). What they
share:

* `kvIfaceOf api`: the `clientv3.KV` interface value of the `*kv` `api`; its methods are `kv`'s.
* **The floor of a revision the caller knows etcd has reached** (unit W-M3): in the server's
  model `etcdReached lo` is a log the server witnessed (`E.Nx`, strict M1: the KV model of a
  committed raft prefix, `kvNxOn`; mvcc's `certOk` until then) longer than `lo`, or `lo ≤ 0`
  (`nx_of_reached`). The caller's update (`kvAnyAu`, from `etcdKV` in
  its own invariant with the state's revision as a monotone counter, `kvAnyAu_of_inv`) turns it
  into a result at the state the request linearizes at, at least that log (`kv_client_floor`):
  a write's at the state of the log it met, a linearizable read's at the state of the log read,
  so the answer's revision is at least `lo` (linearizability). The specs' floor `F` (a
  committed log every answer's log extends, the serializable reads' guarantee) is the read side's
  first floor (`floor0_of_read`: `srvApi.kvLogLb`).
* **`context.TODO()`** (`todo_ctx`): a quiet context (`ctxQuiet`: `Err()` is `nil`, the
  `emptyCtx`'s, from Perennial's model of `context`) and `ctxErrClient` at a descriptor whose
  closed flag is `false` for good (`todoCd`), given that `errors.As` can take
  `*rpctypes.EtcdError` as a target (`errors.AsTarget`, a method-set fact `clientErr` carries).
* **Premises** (persistent): `ctxErrClientAll` (every context's `Err()` returns client errors:
  what the contracts at a context need; not derivable from `isContext`, whose `Err()` may return
  any error) and `clientErrsIs` (`clientErrIs` of a client error: what the recipes' `errors.Is`
  needs; not derivable: `errors.isLeafError` says nothing of an `Is` method, gRPC's
  `*status.Error` has one).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.KVService
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.ClientModel
public import Perennial.Ghost.DGhostVar

@[expose] public section

set_option pp.fullNames true
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace client

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3 go_etcd_io.etcd.server.v3.etcdserver

section defs
variable [GooseExts] [go_gctx : GoGlobalContext]

/-- **The `clientv3.KV` interface value of the `*kv` `api`** (what `NewKV` returns). -/
abbrev kvIfaceOf (api : Loc) : GoInterfaceOk :=
  interface.mk (go.GoType.PointerType go_etcd_io.etcd.client.v3.kv.ty) #api

end defs

section prem
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- **The client's errors are client errors as `errors.Is` sees them** (a premise, persistent; see
the file header). -/
def clientErrsIs : IProp GF :=
  iprop(□ ∀ err : GoInterface, ⌜clientErr err⌝ -∗ clientErrIs err)

instance clientErrsIs_persistent : Persistent (clientErrsIs (GF := GF)) := by
  unfold clientErrsIs; infer_instance

end prem

section todo
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- A descriptor of `context.TODO()` (never done): any names whose closed flag is `false` for
good. -/
abbrev todoCd (γ : context.ContextNames) : context.ContextDesc (IProp GF) :=
  ⟨∅, none, γ, iprop(True)⟩

/-- **`context.TODO()` is quiet**: its `Done()` and `Err()` (the embedded `emptyCtx`'s) return `nil`. -/
theorem ctxQuiet_todo : ⊢ ctxQuiet (GF := GF) todoCtxVal := by
  unfold ctxQuiet
  isplitl
  · iintro !> %Φ HΦ
    wp_method_call
    wp_auto
    wp_method_call
    wp_auto
    iexact HΦ
  isplitl
  · iintro !> %Φ HΦ
    wp_method_call
    wp_auto
    wp_method_call
    wp_auto
    iexact HΦ
  unfold ctxDeadline
  iintro !> %Φ HΦ
  wp_method_call
  wp_auto
  wp_method_call
  wp_auto
  iapply HΦ

/-- **`context.TODO()`'s `Err()` returns client errors** (`nil`, always), at a descriptor whose
closed flag is `false` for good. -/
theorem ctxErrClient_todo (hAs : errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty)
    (γ : context.ContextNames) :
    dghostVar (GF := GF) γ.closedGn DFrac.discard false ⊢ ctxErrClient todoCtxVal (todoCd γ) := by
  iintro #Hf
  unfold ctxErrClient
  imodintro
  iintro %cl %Φ Hcl HΦ
  wp_method_call
  wp_auto
  wp_method_call
  wp_auto
  cases cl with
  | Done =>
    iunfold context.ContextClosed at Hcl
    ihave %Hag := dghostVar_agree _ _ _ _ _ $$ Hf Hcl
    simp at Hag
  | _ =>
    iapply HΦ
    · simp only [↓reduceIte]; itrivial
    · ipureintro
      exact ⟨hAs, fun ii h => by cases h⟩
    · iapply go_etcd_io.etcd.cache.v3.errCellOk_nil
    · ileft; ipureintro; rfl

/-- **A descriptor for `context.TODO()`** (see the file header): quiet, with `ctxErrClient`. -/
theorem todo_ctx (hAs : errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty) :
    ⊢ |==> ∃ cd : context.ContextDesc (IProp GF),
      ctxOk todoCtxVal cd ∗ ctxErrClient todoCtxVal cd := by
  iintro
  imod dghostVar_alloc (GF := GF) false with ⟨%γc, Hc⟩
  imod dghostVar_persist γc 1 false $$ Hc with #Hc
  imodintro
  iexists (todoCd ⟨γc, γc⟩)
  isplitl []
  · iapply ctxOk_of_quiet
    isplitl
    · iapply ctxQuiet_todo
    · iapply metadata.outgoingCtxOkC_todo
  iapply ctxErrClient_todo hAs ⟨γc, γc⟩
  iexact Hc

/-- **`context.Background()` is quiet** (item 9, stage 2, 2026-10-18: the adequacy example's
context): its `Done()` and `Err()` (the embedded `emptyCtx`'s) return `nil`. -/
theorem ctxQuiet_background : ⊢ ctxQuiet (GF := GF) context.backgroundCtxVal := by
  unfold ctxQuiet
  isplitl
  · iintro !> %Φ HΦ
    wp_method_call
    wp_auto
    wp_method_call
    wp_auto
    iexact HΦ
  isplitl
  · iintro !> %Φ HΦ
    wp_method_call
    wp_auto
    wp_method_call
    wp_auto
    iexact HΦ
  unfold ctxDeadline
  iintro !> %Φ HΦ
  wp_method_call
  wp_auto
  wp_method_call
  wp_auto
  iapply HΦ

/-- **`context.Background()`'s `Err()` returns client errors** (`nil`, always), at a descriptor
whose closed flag is `false` for good (as `ctxErrClient_todo`). -/
theorem ctxErrClient_background
    (hAs : errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty)
    (γ : context.ContextNames) :
    dghostVar (GF := GF) γ.closedGn DFrac.discard false ⊢
      ctxErrClient context.backgroundCtxVal (todoCd γ) := by
  iintro #Hf
  unfold ctxErrClient
  imodintro
  iintro %cl %Φ Hcl HΦ
  wp_method_call
  wp_auto
  wp_method_call
  wp_auto
  cases cl with
  | Done =>
    iunfold context.ContextClosed at Hcl
    ihave %Hag := dghostVar_agree _ _ _ _ _ $$ Hf Hcl
    simp at Hag
  | _ =>
    iapply HΦ
    · simp only [↓reduceIte]; itrivial
    · ipureintro
      exact ⟨hAs, fun ii h => by cases h⟩
    · iapply go_etcd_io.etcd.cache.v3.errCellOk_nil
    · ileft; ipureintro; rfl

/-- **A descriptor for `context.Background()`** (as `todo_ctx`): quiet, with `ctxErrClient`. -/
theorem background_ctx (hAs : errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty) :
    ⊢ |==> ∃ cd : context.ContextDesc (IProp GF),
      ctxOk context.backgroundCtxVal cd ∗ ctxErrClient context.backgroundCtxVal cd := by
  iintro
  imod dghostVar_alloc (GF := GF) false with ⟨%γc, Hc⟩
  imod dghostVar_persist γc 1 false $$ Hc with #Hc
  imodintro
  iexists (todoCd ⟨γc, γc⟩)
  isplitl []
  · iapply ctxOk_of_quiet
    isplitl
    · iapply ctxQuiet_background
    · iapply metadata.outgoingCtxOkC_background
  iapply ctxErrClient_background hAs ⟨γc, γc⟩
  iexact Hc

end todo

/-! ## A client that does not track the abstract state (2026-10-15, unit T2) -/

section anyAu
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- **A step never lowers the state's revision** (a step commits one revision or none). -/
theorem commit_rev (σ : KVState) (cs : List mvcc.Change) : σ.rev ≤ (σ.commit cs).rev := by
  unfold KVState.commit; split <;> simp [KVState.rev]

theorem kvOpStep_rev (op : KVOp) (σ : KVState) : σ.rev ≤ (kvOpStep op σ).rev := by
  cases op <;> simp only [kvOpStep] <;> (repeat' split) <;>
    (first | exact Nat.le_refl _ | exact commit_rev _ _)

/-- **A floor a client may take** (strict M1): the empty log (no floor), or a log the server
witnessed (`E.Nx`, the apply chain's witness: the KV model of a committed raft prefix). Until M1
mvcc's `certOk`, whose first case (`NewStore`'s two revisions) was free. -/
def nxOrNil (E : apply.AEnv GF) (l : mvcc.Log) : IProp GF := iprop(⌜l = []⌝ ∨ E.Nx l)

/-- **Any operation's update, with the floor of a certified log** (persistent; 2026-10-15, unit
T2; unit W-M3: the floor): what a client that does not track etcd's abstract state hands the
server's specs. For every operation and every log `l` the server witnessed (`E.Nx`, strict M1: the
KV model of a committed raft prefix; `etcdReached`'s logs), the client gets, now, an update whose
result is that the state it linearized at is at least `l` (`l.length ≤ σ.rev + 1`): the committed
KV state extends every certified log, and the state only grows. It has it from `etcdKV` in an
invariant of its own, with the state's revision as a monotone counter (`kvAnyAu_of_inv`). -/
def kvAnyAu (E : apply.AEnv GF) (γ : ReadNames) : IProp GF :=
  iprop(□ ∀ (op : KVOp) (l : mvcc.Log), nxOrNil E l ={⊤}=∗
    kvOpAu γ.kv op (fun σ => iprop(⌜l.length ≤ σ.rev + 1⌝)))

/-- A range's update is a read update (a range does not step the state). -/
theorem kvOpAu_range (γk : KVNames) (o : OpFull) (Q : KVState → IProp GF) :
    kvOpAu γk (.range o) Q ⊢ kvReadAu γk Q := by
  have h : kvOpStep (KVOp.range o) = fun σ => σ := by funext σ; rfl
  unfold kvOpAu kvReadAu
  rw [h]

instance kvAnyAu_persistent (E : apply.AEnv GF) (γ : ReadNames) :
    Persistent (kvAnyAu (GF := GF) E γ) := by
  unfold kvAnyAu; infer_instance

/-- The namespace of a client's invariant holding `etcdKV`. -/
def kvClientN : Namespace := nroot .@ "kv_client"

theorem kvClientN_mask : (↑kvClientN : CoPset) ⊆ (⊤ \ ↑srvRaftN) \ ↑kvN :=
  Perennial.mask_ndot_ne2 nroot _ _ _ (by decide) (by decide)

/-- **A client's invariant holding the abstract state** (unit W-M3: with its revision as a
monotone counter at `γm`, so a revision the client saw is a lower bound of every later state). -/
def kvClientInv (γ : ReadNames) (γm : GName) : IProp GF :=
  inv kvClientN iprop(∃ σ : KVState, etcdKV γ.kv σ ∗ monoNatAuthOwn γm 1 σ.rev)

instance kvClientInv_persistent (γ : ReadNames) (γm : GName) :
    Persistent (kvClientInv (GF := GF) γ γm) := by
  unfold kvClientInv; infer_instance

/-- **A client's invariant, allocated** from `etcdKV`. -/
theorem kvClientInv_alloc (γ : ReadNames) (σ : KVState) (Em : CoPset) :
    etcdKV (GF := GF) γ.kv σ ⊢ |={Em}=> ∃ γm : GName, kvClientInv γ γm := by
  iintro Hσ
  imod (mono_nat_own_alloc (GF := GF) σ.rev) with ⟨%γm, Hm, -⟩
  imod inv_alloc kvClientN Em (iprop(∃ σ : KVState, etcdKV γ.kv σ ∗ monoNatAuthOwn γm 1 σ.rev))
    $$ [Hσ Hm] with #Hinv
  · inext; iexists σ; iframe Hσ Hm
  imodintro
  iexists γm
  iunfold kvClientInv
  iexact Hinv

/-- **A certified log is below the committed KV state** (`kv_cert_floor`, at the merged KV
invariant `kvInv`; no-mode N3 m5a: until then at the auth-off `kvInvOff`). -/
theorem kv_cert_floorM (γ : ServerRaftNames) (γk : KVNames)
    (x : String) (hx1 : x ≠ "server_kv") (hx3 : x ≠ "raft_commit") (l : mvcc.Log) (σ : KVState) :
    ⊢ kvInv (GF := GF) γ γk -∗ srvRaftLogInv γ -∗ kvNxOn γ γk l -∗
      etcdKV γk σ ={⊤ \ ↑(nroot.@x)}=∗ etcdKV γk σ ∗ ⌜l.length ≤ σ.rev + 1⌝ := by
  have hr0 : (↑srvRaftN : CoPset) ⊆ (⊤ \ ↑(nroot.@x)) \ ↑kvN :=
    mask_ndot_ne2 "raft_commit" x "server_kv" (Ne.symm hx3) (by decide)
  have hr : (↑srvRaftN : CoPset) ⊆ (⊤ \ ↑(nroot.@x)) \ ↑kvMainN :=
    fun p hp => kvN_diff_main _ p (hr0 p hp)
  have hk : (↑kvN : CoPset) ⊆ ⊤ \ ↑(nroot.@x) := mask_ndot_ne' nroot "server_kv" x (Ne.symm hx1)
  iintro #HkI #HrI #Hc Hσ
  ihave #HkI' := HkI
  iunfold kvInv at HkI'
  icases HkI' with ⟨#HkI', -⟩
  have HkvM := kvMainN_sub
  iinv HkI' with >Hi Hclose
  icases Hi with ⟨%L, HL, Hσ', Hh, %Hok', #Hw, HG⟩
  iunfold etcdKV at Hσ
  ihave %Hag := ghostVar_agree γk.st _ _ _ _ $$ Hσ' Hσ
  ihave Hp : iprop(|={(⊤ \ ↑(nroot.@x)) \ ↑kvMainN}=> srvRLog γ L ∗
      ⌜l.length ≤ (kvModel γk L).length⌝) $$ [HL Hc]
  · iunfold kvNxOn at Hc
    icases Hc with ⟨%A, #HA, %hA⟩
    obtain ⟨hA, -⟩ := hA
    imod srvRLog_lb γ ((⊤ \ ↑(nroot.@x)) \ ↑kvMainN) hr L A $$ HrI HL HA with ⟨HL, %Hp⟩
    ihave %HAi := srvRLogLb_idx γ A $$ HA
    obtain ⟨A', HA'L, HAA'⟩ := srv_eqv_prefix γ A L HAi Hp.1 Hp.2.1 Hp.2.2
    imodintro; iframe HL; ipureintro
    have := (kvModel_prefix γk A' L HA'L).length_le
    have he := (kvModel_eqv γ γk A A' HAA' Hok'.2.2.2.1).1
    rw [← hA, he]; exact this
  imod Hp with ⟨HL, %Hle⟩
  imod Hclose $$ [HL Hσ' Hh HG] with -
  · inext; iexists L; iframe HL Hσ' Hh Hw HG; ipureintro; exact Hok'
  imodintro
  iunfold etcdKV
  iframe Hσ
  ipureintro
  rw [← Hag]
  simp only [kvModelSt, kvStateOf_rev, kvStateOf_kvs]
  omega

/-- **The read-side law: a revision reached is at most the KV's revision** (`kv_revLbZ_le`, at the
merged KV invariant `kvInv`; no-mode N3 m5a: until then at the auth-off `kvInvOff`): a revision `n`
the cluster's KV has reached (`kvRevLbZ`) is at most the revision of the clients' KV state. -/
theorem kv_revLbZ_leM (γ : ServerRaftNames) (γk : KVNames) (E : CoPset) (hE : ↑kvN ⊆ E) (n : Int)
    (σ : KVState) :
    ⊢ kvInv (GF := GF) γ γk -∗ kvRevLbZ γk n -∗ etcdKV γk σ ={E}=∗
      etcdKV γk σ ∗ ⌜n ≤ (σ.rev : Int)⌝ := by
  iintro #Hinv #Hlb Hc
  iunfold kvInv at Hinv
  icases Hinv with ⟨#Hinv, -⟩
  have HkvM := kvMainN_sub_of hE
  iinv Hinv with >Hi Hclose
  icases Hi with ⟨%L, HL, Hσ, Hh, %Hok, #Hw, HG⟩
  iunfold etcdKV at Hc
  ihave %Hag := ghostVar_agree γk.st _ _ _ _ $$ Hσ Hc
  iunfold kvRevLbZ at Hlb
  icases Hlb with ⟨%L₀, #H0, %Hn⟩
  have hrl := Hok.2.2.2.2.2.2.1
  iunfold srvRLog at HL
  ihave #H0' : monoListLbOwn γ.raft.log L₀ $$ []
  · iExactEq H0; rw [hrl]
  ihave %Hp := mono_list_auth_lb_valid γ.raft.log _ L L₀ $$ HL H0'
  imod Hclose $$ [HL Hσ Hh HG] with -
  · inext; iexists L; iunfold srvRLog; iframe HL Hσ Hh Hw HG; ipureintro; exact Hok
  imodintro
  iunfold etcdKV
  iframe Hc
  ipureintro
  have hpre : kvModel γk L₀ <+: kvModel γk L := kvModel_prefix _ _ _ Hp.2
  have hlen := hpre.length_le
  rw [← Hag]
  simp only [kvStateOf_rev]
  omega

/-- **A log a member's store witnesses is one of the cluster's past** (#102 item 7): the KV model of a committed raft
prefix (`kvNxOn`), read on the cluster's requested log. -/
theorem kvPastLog_of_nx (γ : ServerRaftNames) (γk : KVNames) (l : mvcc.Log) :
    ⊢ kvInv (GF := GF) γ γk -∗ srvRaftLogInv γ -∗ kvNxOn γ γk l ={⊤}=∗ kvPastLog γk l := by
  iintro #Hinv #Hr #Hc
  iunfold kvNxOn at Hc
  icases Hc with ⟨%A, #HA, %hA⟩
  imod (srvReqLogLb_of_rlogLb γ ⊤ (fun _ _ => CoPset.mem_full) A) $$ Hr HA with ⟨%L₀, #HL0, %Heqv⟩
  iunfold kvInv at Hinv
  icases Hinv with ⟨#Hinv, -⟩
  have HkvM := kvMainN_sub
  iinv Hinv with >Hi Hclose
  icases Hi with ⟨%L, HL, Hσ, Hh, %Hok, #Hw, HG⟩
  imod Hclose $$ [HL Hσ Hh HG] with -
  · inext; iexists L; iframe HL Hσ Hh Hw HG; ipureintro; exact Hok
  imodintro
  have hm := (kvModel_eqv γ γk A L₀ Heqv Hok.2.2.2.1).1
  iunfold kvPastLog
  iexists L₀
  isplitr
  · rw [Hok.2.2.2.2.2.2.1]; iunfold srvReqLogLb at HL0; iexact HL0
  ipureintro; rw [← hm]; exact hA.1

/-- `kvPastLog_of_nx` from a request handler's read view and the store's witness (as `readM_keys`). -/
theorem kvPastLog_of_readM (on : Bool) (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) (l : mvcc.Log) :
    ⊢ isServerReadM on s E γr -∗ E.Nx l ={⊤}=∗ kvPastLog γr.kv l := by
  iintro #Hsrd Hok
  ihave #Hcore := srvKVCoreM_of_readM on s E γr $$ Hsrd
  irevert Hcore
  rw [srvKVCoreM_true]
  iintro #Hcore
  icases Hcore with ⟨#HkI, -, #HrI, -, -, %HNx⟩
  rw [HNx]
  iapply (kvPastLog_of_nx γr.raft γr.kv l) $$ HkI HrI Hok

/-- **The read-side law of a past state** (#102 item 7, 2026-12-22; as `kv_revLbZ_leM`): with the KV invariant, the
clients' KV state extends every state of the KV's past (`kvPast`): the same compaction revision and base, more changes. -/
theorem kvPast_leM (γ : ServerRaftNames) (γk : KVNames) (E : CoPset) (hE : ↑kvN ⊆ E) (σ σ' : KVState) :
    ⊢ kvInv (GF := GF) γ γk -∗ kvPast γk σ -∗ etcdKV γk σ' ={E}=∗
      etcdKV γk σ' ∗ ⌜σ.compacted = σ'.compacted ∧ σ.base = σ'.base ∧ σ.changes <+: σ'.changes⌝ := by
  iintro #Hinv #Hp Hc
  iunfold kvInv at Hinv
  icases Hinv with ⟨#Hinv, -⟩
  have HkvM := kvMainN_sub_of hE
  iinv Hinv with >Hi Hclose
  icases Hi with ⟨%L, HL, Hσ, Hh, %Hok, #Hw, HG⟩
  iunfold etcdKV at Hc
  ihave %Hag := ghostVar_agree γk.st _ _ _ _ $$ Hσ Hc
  iunfold kvPast at Hp
  icases Hp with ⟨%l, %lt, #Hl, %Hs⟩
  iunfold kvPastLog at Hl
  icases Hl with ⟨%L₀, #H0, %Hm⟩
  have hrl := Hok.2.2.2.2.2.2.1
  iunfold srvRLog at HL
  ihave #H0' : monoListLbOwn γ.raft.log L₀ $$ []
  · iExactEq H0; rw [hrl]
  ihave %Hpre := mono_list_auth_lb_valid γ.raft.log _ L L₀ $$ HL H0'
  imod Hclose $$ [HL Hσ Hh HG] with -
  · inext; iexists L; iunfold srvRLog; iframe HL Hσ Hh Hw HG; ipureintro; exact Hok
  imodintro
  iunfold etcdKV
  iframe Hc
  ipureintro
  have hp : l <+: kvModel γk L := Hm ▸ kvModel_prefix _ _ _ Hpre.2
  have hne : l ≠ [] := by
    intro he
    have h0 : γk.log0 <+: l := Hm ▸ kvModel_prefix γk [] L₀ List.nil_prefix
    rw [he] at h0
    exact Hok.2.2.2.2.2.1.1 (List.prefix_nil.1 h0)
  rw [Hs, ← Hag]
  obtain ⟨t, ht⟩ := hp
  rw [← ht]
  obtain ⟨c, l', rfl⟩ := List.exists_cons_of_ne_nil hne
  refine ⟨rfl, ?_, ?_⟩
  · simp [kvStateOf, mvcc.stateAt]
  · simp [kvStateOf]

/-- **The floor of a witnessed log, in the client's counter**: the client's state (in its
invariant) is the committed one, at least the witnessed log (`kv_cert_floor`, at the server's
witness `E.Nx = kvNxOn`, `srvKVInvs`'s tie); its revision is a lower bound from now on. -/
theorem kv_client_floor (E : apply.AEnv GF) (γ : ReadNames) (γm : GName) (l : mvcc.Log) :
    ⊢ srvKVInvs (GF := GF) E γ -∗ kvClientInv γ γm -∗ nxOrNil E l ={⊤}=∗
      ∃ n : Nat, monoNatLbOwn γm n ∗ ⌜l.length ≤ n + 1⌝ := by
  iintro #Hinvs #Hinv Hc
  iunfold nxOrNil at Hc
  icases Hc with (%Hn | Hc)
  · subst Hn
    imod (monoNatLbOwn_0 (GF := GF) γm) with #H0
    imodintro
    iexists 0
    iframe H0
    ipureintro; simp
  iunfold srvKVInvs at Hinvs
  icases Hinvs with ⟨#HkI, -, #HrI, -, -, -, %HNx, -⟩
  rw [HNx]
  iunfold kvClientInv at Hinv
  iinv Hinv with >Hi Hclose
  icases Hi with ⟨%σ, Hσ, Hm⟩
  unfold kvClientN
  imod kv_cert_floorM γ.raft γ.kv "kv_client" (by decide) (by decide) l σ
    $$ HkI HrI Hc Hσ with ⟨Hσ, %Hle⟩
  ihave #Hlb := monoNatLbOwn_get γm 1 σ.rev $$ Hm
  imod Hclose $$ [Hσ Hm] with -
  · inext; iexists σ; iframe Hσ Hm
  imodintro
  iexists σ.rev
  iframe Hlb
  ipureintro; exact Hle

/-- **A range's update, with the floor of a witnessed log** (persistent; 2026-10-20, cachekv):
`kvAnyAu` at the ranges only, what a get needs (`kv_get_server_r`), which a client has from
`etcdKV` in its invariant (`kvRangeAu_of_inv`). -/
def kvRangeAu (E : apply.AEnv GF) (γ : ReadNames) : IProp GF :=
  iprop(□ ∀ (o : OpFull) (l : mvcc.Log), nxOrNil E l ={⊤}=∗
    kvOpAu γ.kv (.range o) (fun σ => iprop(⌜l.length ≤ σ.rev + 1⌝)))

instance kvRangeAu_persistent (E : apply.AEnv GF) (γ : ReadNames) :
    Persistent (kvRangeAu (GF := GF) E γ) := by
  unfold kvRangeAu; infer_instance

/-- `kvAnyAu` gives the ranges' updates. -/
theorem kvAnyAu_range (E : apply.AEnv GF) (γ : ReadNames) :
    kvAnyAu (GF := GF) E γ ⊢ kvRangeAu E γ := by
  iintro #H
  iunfold kvAnyAu at H
  iunfold kvRangeAu
  iintro !> %o %l Hc
  iapply H $$ %(KVOp.range o) %l Hc

/-- **`kvRangeAu` from `etcdKV` in the client's invariant** (`kvAnyAu_of_inv` at the ranges). -/
theorem kvRangeAu_of_inv (E : apply.AEnv GF) (γ : ReadNames) (γm : GName) :
    srvKVInvs E γ ∗ kvClientInv γ γm ⊢ kvRangeAu (GF := GF) E γ := by
  have Hm := kvClientN_mask
  iintro ⟨#Hinvs, #Hinv⟩
  iunfold kvRangeAu
  iintro !> %o %l Hc
  imod kv_client_floor E γ γm l $$ Hinvs Hinv Hc with ⟨%n, #Hlb, %Hn⟩
  imodintro
  iunfold kvOpAu
  iunfold kvAu
  iintro !>
  iauintro
  unfold atomic_acc
  iunfold kvClientInv at Hinv
  iinv Hinv with >Hi Hclose
  icases Hi with ⟨%σ, Hσ, Hmn⟩
  ihave %Hv := monoNatLbOwn_valid γm 1 σ.rev n $$ Hmn Hlb
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
  iapply fupd_mask_intro (Std.LawfulSet.empty_subset)
  iintro Hmask
  iexists σ
  iframe Hσ
  isplit
  · iintro Hσ
    imod Hmask with -
    imod Hclose $$ [Hσ Hmn] with -
    · inext; iexists σ; iframe Hσ Hmn
    imodintro
    itrivial
  · iintro ⟨Hσ, -⟩
    imod Hmask with -
    imod (mono_nat_own_update (GF := GF) (γ := γm) (kvOpStep (.range o) σ).rev
      (kvOpStep_rev (.range o) σ)) $$ Hmn with ⟨Hmn, -⟩
    imod Hclose $$ [Hσ Hmn] with -
    · inext; iexists (kvOpStep (.range o) σ); iframe Hσ Hmn
    imodintro
    iintro !>
    ipureintro
    omega

end anyAu

section floor
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [mvcc_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]

/-- **A witnessed log for a revision etcd has reached** (unit W-M3; see the file header; strict
M1: the server's raft witness in place of mvcc's `certOk`): in the server's model (in the auth
mode off) `etcdReached lo` is `lo ≤ 0` or a log the server witnessed (`E.Nx`: the KV model of a
committed raft log, `srvReachedAt`'s, at `srvKVInvs`'s tie `E.Nx = kvNxOn`) longer than `lo`. -/
theorem nx_of_reached (E : apply.AEnv GF) (γr : ReadNames) (lo : w64) :
    srvKVInvs E γr ∗ etcdReached (EM := v3rpc.etcdModelOfServer E γr false) lo ⊢
      |={⊤}=> ∃ l : mvcc.Log, nxOrNil E l ∗ ⌜sint.Z lo ≤ 0 ∨ sint.Z lo < l.length⌝ := by
  iintro ⟨#Hinvs, #Hr⟩
  iunfold srvKVInvs at Hinvs
  icases Hinvs with ⟨#HkI, -, #HrI, -, -, -, %HNx, -⟩
  unfold etcdReached
  icases Hr with (%Hle | ⟨%r', %Hle, #Hat⟩)
  · imodintro
    iexists []
    isplitl
    · iunfold nxOrNil; ileft; ipureintro; rfl
    · ipureintro; left; exact Hle
  · rw [v3rpc.etcdModelOfServer_etcdReachedAt]
    unfold v3rpc.srvReachedAt srvApi.srvRevLbA
    icases Hat with ⟨%A, #HA, %Hlt⟩
    -- (R8 round 4) the witness carries the model's key bound, from the KV invariant
    imod (kvInvOn_keysA γr A) $$ HkI HrI HA with %Hk
    imodintro
    iexists (kvModel γr.kv A)
    iunfold nxOrNil
    rw [HNx]
    isplitl
    · iright; unfold kvNxOn; iexists A; iframe HA; ipureintro; exact ⟨rfl, Hk⟩
    · ipureintro; right; exact Int.lt_of_le_of_lt Hle Hlt

/-- **A certified log's witness is the server's** (in the auth mode off, at `srvKVInvs`'s tie
`E.Nx = kvNxOn`): `srvApi.kvNx γr`, what the server's model's laws take
(`v3rpc.etcdReached_of_nx`, `v3rpc.etcdState_of_nx`). -/
theorem srvLogCert_kvNx (E : apply.AEnv GF) (γr : ReadNames) (log : mvcc.Log)
    (hNx : E.Nx = kvNxOn γr.raft γr.kv) :
    srvLogCert E log ⊢ srvApi.kvNx γr log := by
  iunfold srvLogCert
  iintro ⟨-, #Hnx, -, -⟩
  rw [hNx]
  iunfold kvNxOn at Hnx
  icases Hnx with ⟨%A, #HA, %hA⟩
  iunfold srvApi.kvNx
  iexists A
  iframe HA
  ipureintro; exact hA

/-- **The server's witness tie**, from its KV invariants. -/
theorem srvKVInvs_nx (E : apply.AEnv GF) (γr : ReadNames) :
    srvKVInvs E γr ⊢ ⌜E.Nx = kvNxOn γr.raft γr.kv⌝ := by
  iintro #Hinvs
  iunfold srvKVInvs at Hinvs
  icases Hinvs with ⟨-, -, -, -, -, -, %h, -⟩
  ipureintro; exact h

/-- **The read side's first floor** (`isServerRead`'s: a floor of the committed log of at least
`NewStore`'s two revisions, which every request may take as its floor `F`; unit W-M3: the clients'
floors come from their updates, `kvAnyAu`, so the specs' floor is this one; strict M1:
`srvApi.kvLogLb` in place of mvcc's `idxCert`). -/
theorem floor0_of_read (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) :
    isServerRead (GF := GF) s E γr ⊢
      ∃ F : mvcc.Log, srvApi.kvLogLb E.γs F ∗ ⌜2 ≤ F.length ∧ mvcc.LogPutsLe etcdKeyMax F⌝ := by
  iintro #Hsrd
  iunfold isServerRead at Hsrd
  icases Hsrd with ⟨%v, Hsrd⟩
  iunfold srvReadFieldsAt at Hsrd
  icases Hsrd with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, ⟨%F0, #HF0, %HF02⟩, -⟩
  iexists F0
  iframe HF0
  ipureintro; exact HF02

/-- **The read side's first floor, at the view keyed on the deployment's auth setting `on`**
(`floor0_of_read` at `isServerReadM`; no-mode N3 m5a). -/
theorem floor0_of_readM (on : Bool) (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) :
    isServerReadM (GF := GF) on s E γr ⊢
      ∃ F : mvcc.Log, srvApi.kvLogLb E.γs F ∗ ⌜2 ≤ F.length ∧ mvcc.LogPutsLe etcdKeyMax F⌝ := by
  iintro #Hsrd
  iunfold isServerReadM at Hsrd
  icases Hsrd with ⟨%v, Hsrd⟩
  iunfold srvReadFieldsAtM at Hsrd
  icases Hsrd with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, ⟨%F0, #HF0, %HF02⟩, -⟩
  iexists F0
  iframe HF0
  ipureintro; exact HF02

/-- **The server's KV invariants, of the read view keyed on `on`** (`srvKVInvs_of_read` at
`isServerReadM`: the merged `srvKVInvs`, in either setting of the deployment's auth; no-mode N3 m5a). -/
theorem srvKVInvs_of_readM (on : Bool) (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) :
    isServerReadM (GF := GF) on s E γr ⊢ srvKVInvs E γr := by
  iintro #Hsrd
  iunfold isServerReadM at Hsrd
  icases Hsrd with ⟨%v, Hsrd⟩
  iunfold srvReadFieldsAtM at Hsrd
  icases Hsrd with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, #HU, -⟩
  iunfold srvKVInvsU at HU
  icases HU with ⟨#Hk, -⟩
  iexact Hk

end floor

end client
end EtcdGrove
end Perennial
