/-
**The KV handlers' reply bounds at a workload** (#81, the FIT route's step 3a, 2026-12-06; design
`grpc/s12f/FIT-A-DESIGN.md` §1, §3, §4.1; step 2's pin `kvWlIs`, `grpc/s13f/FIT-A2-TEXTS.md` §4). Lean-first (no
Rocq counterpart). Proof-internal: no trust, no spec, no statement of an existing spec changes.

**The largest reply** (`kvReplyMax w n`): at a cluster whose KV workload is `w` (the pin `kvWlIs γk (some w)`)
and whose servers' transaction budget is `n` (the configured `MaxTxnOps`, as the `Txn` handler's own check
`txnAllCheck (sint.Z n)` sees it: `txnBranches_le_of_check`), the largest of a Range, a Put, a DeleteRange, a
Compaction and a flat Txn of at most `n` operations, each at most `w.keys.length` key-values of at most
`EtcdPb.kvRecMax w.keyMax w.valMax` bytes. Every real server configures `MaxTxnOps` 128 (dist's `server.go`,
etcdstart's `common.go`), far below the scope restriction's cap `v3rpc.maxTxnOpsCap` (4999, `maxTxnOpsOk_iff`); the
bound grows with the budget (`kvReplyMax_mono`), so the cap's is the largest any admitted server sends
(`kvReplyMax_le_cap`). The content-level bounds (`putResp_le_kvReplyMax`, ...) are step 1's (`ReplySize.lean`) at the
workload's key and value bounds.

**The certified log is within the workload** (`kvInv_inA`, beside `kvInv_keysA`): the KV invariant's `kvWorkOff` keeps
every committed entry within the pinned workload (`kvWlOk`), so the KV model of every committed raft prefix is within
it (`kvModel_in`); with auth off the store's witness `E.Nx` is that model's (`srvKVInvsOff`' tie), so every log a handler
post certifies is within it (`srvKVInvs_logIn`).

**The handler-level bounds**, over S6R's posts (their runtime cells, D12kv): a frozen reply at the post's response
(any content `c` with the reply type's `…RoC resp c`, as the registered `send` holds it) is at most `kvReplyMax w n`:
`putApplied_replyLe` (Put), `deleteApplied_replyLe` (DeleteRange), `compactResp_replyLe` (Compaction, from
`compactOut`'s cells; at most `hdrRecMax`, any workload). The contents' unknown fields are read off the runtime
cells (`pbMsg … []`) by agreement (`pbMsg_uf_agree`).

**Range and read-only Txn** (step 3a continued, ledger 2026-12-06: the runtime cells `txn.rangeRespRt`,
`txn.respsRt` pin their frozen contents' unknown fields): `rangeAnsOkM_replyLe` (Range: the key-values the server's
answer of a state of the certified log, `srvRangeOk_in`, read off the shared view by `kvsRoC_kvsIs_kv`) and
`txnReadAnsM_replyLe` (a read-only Txn, each branch at most `n` operations: the handler's own checks;
every member a get's answer, `respOpsRoC_gets_flat`, the members' size the runtime cells' by `respOpsFz_agree`).

**The writing Txn** (step 3a, ledger 2026-12-06: `txn.responseOpIs` ties a put's previous key-value and a delete's
previous key-values to the state the operation ran on): `txnAppliedAns_replyLe` (each branch flat and of at most
`n` operations: the handler's own checks; every state of the server's run sorted and within the
workload, `txnApplied_log`, `mvcc.applyChanges_in`; every member flat within it, `respOpsRoC_flat`).

**The budget `n`** (2026-12-06, FIT step-5 draft §6.2 item 1): the Txn lemmas take each branch at most `n`
operations, which the `Txn` handler's post gives at its own budget (`kvServer.Txn.spec`'s `none` arm of
`txnAllCheck (sint.Z n)` and the `ok` post's `txnModelOf cs ts es = some t`: `txnBranches_le_of_check`), so the
bound is at the server's configured `MaxTxnOps`, not at the scope restriction's cap.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.ServerKV
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.RecvLimit
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.KVApplyOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.KVWorkload
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.ReplySize
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbTxnResponse
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbCompactionResponse

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3 go_etcd_io.etcd.server.v3.etcdserver

/-! ## The transaction budget -/

namespace v3rpc

/-- **The largest transaction budget the server's scope admits** (`maxTxnOpsOk`, `RecvLimit.lean`: a `MaxTxnOps`
of at most 4999), as a named constant: the largest budget `kvReplyMax` is taken at (`kvReplyMax_le_cap`). -/
@[word_unfold] def maxTxnOpsCap : Nat := 4999

/-- The scope restriction, over the named constant (`maxTxnOpsOk`'s own text unchanged). -/
theorem maxTxnOpsOk_iff (n : Int) : maxTxnOpsOk n ↔ n ≤ (maxTxnOpsCap : Int) := by
  unfold maxTxnOpsOk maxTxnOpsCap
  constructor <;> intro h <;> omega

/-- The transaction model of checked operations has one operation per request operation. -/
theorem toTxnOps_length : ∀ (us : List ReqOp) (ts : List TxnOp), ReqOp.toTxnOps us = some ts → ts.length = us.length
  | [], ts, h => by
    simp only [ReqOp.toTxnOps, Option.some.injEq] at h
    subst h; rfl
  | u :: us, ts, h => by
    cases h1 : ReqOp.toTxnOp u <;> cases h2 : ReqOp.toTxnOps us <;>
      simp only [ReqOp.toTxnOps, h1, h2, reduceCtorEq, Option.some.injEq] at h
    subst h
    simp [toTxnOps_length us _ h2]

/-- **A checked transaction's model has each branch within the budget**: past `txnAllCheck m` (the `Txn` handler's
checks at its budget `m`, the `none` arm of `kvServer.Txn.spec`'s post), each branch of its model
(`txnModelOf`, the handler's `ok` post) has at most `m` operations (`checkTxnRequest`'s width check). -/
theorem txnBranches_le_of_check {m : Int} {cs : List CmpModel} {ts es : List ReqOp} {t : TxnModel}
    (hck : txnAllCheck m cs ts es = none) (hm : txnModelOf cs ts es = some t) :
    t.thenOps.length ≤ m.toNat ∧ t.elseOps.length ≤ m.toNat := by
  have hc : txnReqOk m cs ts es := by
    unfold txnAllCheck at hck
    unfold txnReqOk
    split at hck
    · cases hck
    · assumption
  have hw := ((txnCheck_ok_iff m cs ts es).1 hc).1
  obtain ⟨ts', es', h1, h2, h3⟩ := txnModelOf_of_check hc
  rw [hm, Option.some.injEq] at h3
  subst h3
  have l1 := toTxnOps_length ts ts' h1
  have l2 := toTxnOps_length es es' h2
  unfold txnWidth at hw
  simp only [l1, l2]
  omega

end v3rpc

/-! ## The largest reply -/

/-- **The largest KV reply** (FIT (A), #81) a member of a cluster with the workload `w` sends, at the transaction
budget `n` (the server's configured `MaxTxnOps`): the largest of Range, DeleteRange, Put, and a flat Txn of at most
`n` operations, each at most `w.keys.length` key-values of `EtcdPb.kvRecMax w.keyMax w.valMax` bytes (a
Compaction's, a header, is below each). -/
def kvReplyMax (w : KVWl) (n : Nat) : Nat :=
  max (max (EtcdPb.hdrRecMax + w.keys.length * EtcdPb.kvRecMax w.keyMax w.valMax + 13)
        (EtcdPb.hdrRecMax + 11 + w.keys.length * EtcdPb.kvRecMax w.keyMax w.valMax))
      (max (EtcdPb.hdrRecMax + EtcdPb.kvRecMax w.keyMax w.valMax)
        (EtcdPb.hdrRecMax + 2 + n *
          EtcdPb.msgLen (EtcdPb.respOpFlatMax w.keyMax w.valMax w.keys.length)))

theorem kvReplyMax_range (w : KVWl) (n : Nat) :
    EtcdPb.hdrRecMax + w.keys.length * EtcdPb.kvRecMax w.keyMax w.valMax + 13 ≤ kvReplyMax w n :=
  Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)

theorem kvReplyMax_del (w : KVWl) (n : Nat) :
    EtcdPb.hdrRecMax + 11 + w.keys.length * EtcdPb.kvRecMax w.keyMax w.valMax ≤ kvReplyMax w n :=
  Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)

theorem kvReplyMax_put (w : KVWl) (n : Nat) :
    EtcdPb.hdrRecMax + EtcdPb.kvRecMax w.keyMax w.valMax ≤ kvReplyMax w n :=
  Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)

theorem kvReplyMax_txn (w : KVWl) (n : Nat) :
    EtcdPb.hdrRecMax + 2 + n *
      EtcdPb.msgLen (EtcdPb.respOpFlatMax w.keyMax w.valMax w.keys.length) ≤ kvReplyMax w n :=
  Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)

theorem kvReplyMax_hdr (w : KVWl) (n : Nat) : EtcdPb.hdrRecMax ≤ kvReplyMax w n :=
  Nat.le_trans (Nat.le_add_right _ _) (kvReplyMax_put w n)

/-- The bound grows with the budget. -/
theorem kvReplyMax_mono (w : KVWl) {n m : Nat} (h : n ≤ m) : kvReplyMax w n ≤ kvReplyMax w m := by
  unfold kvReplyMax
  have := Nat.mul_le_mul_right (EtcdPb.msgLen (EtcdPb.respOpFlatMax w.keyMax w.valMax w.keys.length)) h
  omega

/-- **At a budget the server's scope admits** (`maxTxnOpsOk`), the bound is at most the cap's. -/
theorem kvReplyMax_le_cap (w : KVWl) {n : Int} (h : v3rpc.maxTxnOpsOk n) :
    kvReplyMax w n.toNat ≤ kvReplyMax w v3rpc.maxTxnOpsCap :=
  kvReplyMax_mono w (by rw [v3rpc.maxTxnOpsOk_iff] at h; omega)

/-! ## Key-values within the workload -/

/-- A key of the workload is at most its longest. -/
theorem KVWl.length_le_keyMax (w : KVWl) {k : GoString} (h : k ∈ w.keys) : k.length ≤ w.keyMax := by
  unfold KVWl.keyMax
  generalize w.keys = ks at h
  induction ks with
  | nil => cases h
  | cons a ks ih =>
    simp only [List.map_cons, List.foldr_cons]
    rcases List.mem_cons.1 h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

/-- **A key-value of a state within the workload, as protobuf's content**, is within its bounds. -/
theorem kvIn_kvCOf (w : KVWl) (v : EtcdKv) (h : mvcc.KvIn w.keys w.valMax v) :
    EtcdPb.kvIn w.keyMax w.valMax (mvcc.kvCOf v) :=
  ⟨w.length_le_keyMax h.1, h.2, rfl⟩

/-! ## The content-level bounds at a workload -/

theorem putResp_le_kvReplyMax (w : KVWl) (n : Nat) (c : EtcdPb.PutRespC) (hu : EtcdPb.putRespUfNil c)
    (hk : ∀ k, c.prevKv = some k → EtcdPb.kvIn w.keyMax w.valMax k) : EtcdPb.putRespSize c ≤ kvReplyMax w n :=
  Nat.le_trans (EtcdPb.putRespSize_le c hu hk) (kvReplyMax_put w n)

theorem delRangeResp_le_kvReplyMax (w : KVWl) (n : Nat) (c : EtcdPb.DelRangeRespC) (hu : EtcdPb.delRangeRespUfNil c)
    (hk : ∀ k ∈ c.prevKvs, EtcdPb.kvIn w.keyMax w.valMax k) (hn : c.prevKvs.length ≤ w.keys.length) :
    EtcdPb.delRangeRespSize c ≤ kvReplyMax w n := by
  have h1 := EtcdPb.delRangeRespSize_le c hu hk
  have h2 := Nat.mul_le_mul_right (EtcdPb.kvRecMax w.keyMax w.valMax) hn
  have h3 := kvReplyMax_del w n
  omega

theorem rangeResp_le_kvReplyMax (w : KVWl) (n : Nat) (c : EtcdPb.RangeRespC) (hu : EtcdPb.rangeRespUfNil c)
    (hk : ∀ k ∈ c.kvs, EtcdPb.kvIn w.keyMax w.valMax k) (hn : c.kvs.length ≤ w.keys.length) :
    EtcdPb.rangeRespSize c ≤ kvReplyMax w n := by
  have h1 := EtcdPb.rangeRespSize_le c hu hk
  have h2 := Nat.mul_le_mul_right (EtcdPb.kvRecMax w.keyMax w.valMax) hn
  have h3 := kvReplyMax_range w n
  omega

theorem compactResp_le_kvReplyMax (w : KVWl) (n : Nat) (c : EtcdPb.CompactRespC) (hu : EtcdPb.compactRespUfNil c) :
    EtcdPb.compactRespSize c ≤ kvReplyMax w n :=
  Nat.le_trans (EtcdPb.compactRespSize_le c hu) (kvReplyMax_hdr w n)

theorem txnResp_le_kvReplyMax (w : KVWl) (n : Nat) (t : EtcdPb.TxnRespC)
    (h : EtcdPb.txnRespFlatIn w.keyMax w.valMax w.keys.length t)
    (hn : t.responses.length ≤ n) : EtcdPb.txnRespSize t ≤ kvReplyMax w n := by
  have h1 := EtcdPb.txnRespSize_le_flat t h
  have h2 := Nat.mul_le_mul_right (EtcdPb.msgLen (EtcdPb.respOpFlatMax w.keyMax w.valMax w.keys.length)) hn
  have h3 := kvReplyMax_txn w n
  omega

/-- **A state's key-value found by key, within the workload**. -/
theorem findKey_in {ks : List GoString} {vm : Nat} (k : GoString) {s : List EtcdKv}
    (hs : ∀ v ∈ s, mvcc.KvIn ks vm v) : ∀ v, mvcc.findKey k s = some v → mvcc.KvIn ks vm v :=
  fun v h => hs v (List.mem_of_find?_eq_some h)

/-! ## Range and read-only transaction answers within the workload -/

/-- A related list's member has a related partner. -/
theorem forall₂_mem {α β : Type} {R : α → β → Prop} :
    ∀ {l1 : List α} {l2 : List β}, List.Forall₂ R l1 l2 → ∀ a ∈ l1, ∃ b ∈ l2, R a b
  | _, _, .nil, _, h => by cases h
  | _, _, .cons hab t, a, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨_, List.mem_cons_self .., hab⟩
    · obtain ⟨b, hb, r⟩ := forall₂_mem t a h
      exact ⟨b, List.mem_cons_of_mem _ hb, r⟩

theorem respKv_in {ks : List GoString} {vm : Nat} (o : OpFull) (v : EtcdKv) (h : mvcc.KvIn ks vm v) :
    mvcc.KvIn ks vm (txn.respKv o v) := by
  unfold txn.respKv; split
  · exact ⟨h.1, by simp⟩
  · exact h

theorem kvRead_in {ks : List GoString} {vm : Nat} (f : Bool) (v : EtcdKv) (h : mvcc.KvIn ks vm v) :
    mvcc.KvIn ks vm (txn.kvRead f v) := by
  unfold txn.kvRead; split
  · exact ⟨h.1, by simp⟩
  · exact h

theorem leaseZ_in {ks : List GoString} {vm : Nat} (f : Bool) (v : EtcdKv) (h : mvcc.KvIn ks vm v) :
    mvcc.KvIn ks vm (txn.leaseZ f v) := by
  unfold txn.leaseZ; split
  · exact ⟨h.1, h.2⟩
  · exact h

/-- **What `executeRange` sorts**, of a state within (`ks`, `vm`): at most the state's count, each within. -/
theorem srvPre_in {ks : List GoString} {vm : Nat} (o : OpFull) (s : List EtcdKv)
    (hs : ∀ v ∈ s, mvcc.KvIn ks vm v) :
    (txn.srvPre o s).length ≤ s.length ∧ ∀ v ∈ txn.srvPre o s, mvcc.KvIn ks vm v := by
  unfold txn.srvPre
  split
  · simp
  · have hsub : ∀ (lim : Option Nat) (l : List EtcdKv), (mvcc.takeLimit lim l).Sublist l := by
      intro lim l; unfold mvcc.takeLimit; split
      · exact List.take_sublist _ _
      · exact List.Sublist.refl _
    have hs' := (hsub (mvcc.limitOf (txn.rangeLimitOf o)) (rangeIn s o)).trans List.filter_sublist
    constructor
    · refine Nat.le_trans (List.length_filter_le _ _) ?_
      rw [List.length_map]; exact hs'.length_le
    · intro v hv
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (List.mem_filter.1 hv).1
      exact kvRead_in _ x (hs x (hs'.subset hx))

/-- **A Range's answer of a state within (`ks`, `vm`)**: at most the state's count, each within. -/
theorem srvRangeOk_in {ks : List GoString} {vm : Nat} (o : OpFull) (s kvs : List EtcdKv) (more : Bool)
    (hs : ∀ v ∈ s, mvcc.KvIn ks vm v) (h : txn.srvRangeOk o s kvs more) :
    kvs.length ≤ s.length ∧ ∀ v ∈ kvs, mvcc.KvIn ks vm v := by
  obtain ⟨l, ⟨hp, -⟩, -, rfl⟩ := h
  obtain ⟨hl, hm⟩ := srvPre_in o s hs
  have htr : (txn.srvTrunc o l).Sublist l := by
    unfold txn.srvTrunc; split
    · exact List.take_sublist _ _
    · exact List.Sublist.refl _
  constructor
  · rw [List.length_map]
    exact Nat.le_trans htr.length_le (by rw [hp.length_eq]; exact hl)
  · intro v hv
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hv
    exact respKv_in o u (hm u (hp.mem_iff.1 (htr.subset hu)))

/-- **A get's answer in a transaction, of a state within (`ks`, `vm`)**: at most the state's count, each
within. -/
theorem rangeKvsOk_in {ks : List GoString} {vm : Nat} (o : OpFull) (s kvs : List EtcdKv)
    (hs : ∀ v ∈ s, mvcc.KvIn ks vm v)
    (h : ∃ kvs', rangeKvsOk o (rangeSel s o) kvs' ∧ kvs = kvs'.map (txn.leaseZ (txn.fastKeysOnly o))) :
    kvs.length ≤ s.length ∧ ∀ v ∈ kvs, mvcc.KvIn ks vm v := by
  obtain ⟨kvs', ⟨l, hp, -, -, -, rfl⟩, rfl⟩ := h
  have hsel : (rangeSel s o).Sublist s := List.filter_sublist.trans List.filter_sublist
  have ht : (if 0 < sint.Z o.base.limit then l.take (sint.Z o.base.limit).toNat else l).Sublist l := by
    split
    · exact List.take_sublist _ _
    · exact List.Sublist.refl _
  split
  · simp
  · constructor
    · simp only [List.length_map]
      exact Nat.le_trans ht.length_le (by rw [hp.length_eq]; exact hsel.length_le)
    · intro v hv
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hv
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hu
      have := hs x (hsel.subset (hp.mem_iff.1 (ht.subset hx)))
      apply leaseZ_in
      split
      · exact ⟨this.1, by simp⟩
      · exact this

/-- **A read-only transaction's results are its gets' selections**, each of the log's key-values at the revision the
get names. -/
theorem logRes_gets (log : mvcc.Log) (t : TxnModel) (hro : txn.txnReadonly t = true) :
    List.Forall₂ (fun op res => ∃ o, op = .get o ∧ ∃ n, res = .range (rangeSel (txn.logRead log o.base.rev) o) n)
      (t.branch (txn.txnOk (mvcc.stateAfter log) t)) (txn.logRes log t) := by
  unfold txn.logRes txn.runRes
  rw [if_pos hro]
  have hg := txn.readonly_branch t hro (txn.txnOk (mvcc.stateAfter log) t)
  generalize t.branch (txn.txnOk (mvcc.stateAfter log) t) = ops at hg
  induction ops with
  | nil => exact .nil
  | cons op ops ih =>
    refine .cons ?_ (ih fun x hx => hg x (List.mem_cons_of_mem _ hx))
    have h := hg op List.mem_cons_self
    cases op with
    | get o => exact ⟨o, rfl, _, rfl⟩
    | _ => simp [txn.opIsGet] at h

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-! ## The certified log within the workload -/

/-- **A committed raft prefix's model is within the pinned workload** (`kvInv_keysA`'s counterpart): the KV
invariant's work log within it (`kvWorkOff`'s `kvWlOk` at the pin), the prefix's model a prefix's of it. -/
theorem kvInv_inA (γr : ReadNames) (A : List EntryModel) (w : KVWl) :
    ⊢ kvInvOff (GF := GF) γr.raft γr.kv -∗ srvRaftLogInv γr.raft -∗ kvWlIs γr.kv (some w) -∗
      srvRLogLb γr.raft A ={⊤}=∗ ⌜mvcc.LogIn w.keys w.valMax (kvModel γr.kv A)⌝ := by
  iintro #HkI #HrI #Hpin #HA
  iunfold kvInvOff at HkI
  icases HkI with ⟨#HkI, #HkISh, -⟩
  have HkvM := kvMainN_sub
  iinv HkI with >Hi Hclose
  icases Hi with ⟨%Lf, HLf, Hσ', %Hok', #Hw, HG⟩
  ihave #Hw2 := Hw
  iunfold kvWorkOff at Hw2
  icases Hw2 with ⟨-, -, %wl, #Hpin0, %Hwl⟩
  ihave %Hag := kvWlIs_agree γr.kv wl (some w) $$ Hpin0 Hpin
  imod srvRLog_lb γr.raft (⊤ \ ↑kvMainN) srvRaftN_kvMainN
    Lf A $$ HrI HLf HA with ⟨HLf, %Hp⟩
  ihave %HAi := srvRLogLb_idx γr.raft A $$ HA
  imod Hclose $$ [HLf Hσ' HG] with -
  · inext; iexists Lf; iframe HLf Hσ' Hw HG; ipureintro; exact Hok'
  imodintro
  ipureintro
  subst Hag
  obtain ⟨A', hA'L, hA'⟩ := srv_eqv_prefix γr.raft A Lf HAi Hp.1 Hp.2.1 Hp.2.2
  rw [(kvModel_eqv γr.raft γr.kv A A' hA' Hok'.2.2.1).1]
  exact kvModel_in γr.kv A' w (kvWlOk_prefix hA'L Hwl)

/-- **A log the store's witness certifies is within the pinned workload** (auth off: the witness is the model's,
`srvKVInvsOff`' tie `E.Nx = kvNxOff`). -/
theorem srvKVInvs_logIn (E : apply.AEnv GF) (γr : ReadNames) (w : KVWl) (l : mvcc.Log) :
    ⊢ srvKVInvsOff E γr -∗ kvWlIs γr.kv (some w) -∗ E.Nx l ={⊤}=∗ ⌜mvcc.LogIn w.keys w.valMax l⌝ := by
  iintro #Hinvs #Hpin Hnx
  iunfold srvKVInvsOff at Hinvs
  icases Hinvs with ⟨#HkI, -, #HrI, -, -, %hNx, -⟩
  ihave Hnx' : kvNxOff γr.raft γr.kv l $$ [Hnx]
  · rw [← hNx]; iexact Hnx
  iunfold kvNxOff at Hnx'
  icases Hnx' with ⟨%A, #HA, %hA⟩
  imod kvInv_inA γr A w $$ HkI HrI Hpin HA with %h
  imodintro
  ipureintro
  rw [← hA.1]; exact h

/-! ## Unknown fields read off the runtime cells -/

/-- Two hidden-field facts at one location agree on the unknown fields. -/
theorem pbMsg_uf_agree (T : Type) [PbGoType T] [PbLevelCells GF T] (l : Loc) (u1 u2 : List w8) :
    pbMsg (GF := GF) T l u1 ⊢ pbMsg T l u2 -∗ ⌜u1 = u2⌝ := by
  unfold pbMsg
  iintro ⟨-, ⟨%us, #HU, #HUs⟩, -⟩ ⟨-, ⟨%us', #HU', #HUs'⟩, -⟩
  ihave %e := typedPointsto_agree_wand _ _ _ _ _ $$ HU HU'
  subst e
  ihave %e2 := ownSlice_agree _ _ _ _ _ $$ HUs HUs'
  ipureintro; exact e2

/-- A frozen optional header at a header with no unknown fields has none. -/
theorem optHdr_uf_nil (p : Loc) (o : Option EtcdPb.HdrC) :
    pbMsg (GF := GF) etcdserverpb.ResponseHeader p [] ⊢ EtcdPb.optHdr p o -∗
      ⌜∀ hc, o = some hc → hc.uf = []⌝ := by
  cases o with
  | none =>
    iintro - -; ipureintro; intro hc h; cases h
  | some c =>
    simp only [EtcdPb.optHdr]
    unfold EtcdPb.hdrRoC
    iintro #Hp ⟨-, -, #Hp', -⟩
    ihave %e := pbMsg_uf_agree _ p _ _ $$ Hp' Hp
    ipureintro; intro hc h; cases h; exact e

/-! ## The handler-level bounds -/

/-- **A successful `Put`'s reply is at most `kvReplyMax w n`** (auth off, the pin at `some w`): any frozen content at
the post's response (`putRespRoC`, as the registered `send` holds it) has no unknown fields (the runtime cells,
`txn.putRespRt`) and its previous key-value the state's (within the workload: the log the put met is a prefix of
the certified log after, `applyStep_prefix`). The post is given back. -/
theorem putApplied_replyLe (E : apply.AEnv GF) (γr γw : ReadNames) (F : mvcc.Log) (o : OpFull)
    (Q : KVState → IProp GF) (resp : Loc) (r : w64) (w : KVWl) (n : Nat) :
    ⊢ srvKVInvsOff E γr -∗ kvWlIs γr.kv (some w) -∗ v3rpc.putApplied E γw F o Q resp r ={⊤}=∗
      v3rpc.putApplied E γw F o Q resp r ∗
      □ ∀ c : EtcdPb.PutRespC, EtcdPb.putRespRoC resp c -∗ ⌜EtcdPb.putRespSize c ≤ kvReplyMax w n⌝ := by
  iintro #Hinvs #Hpin Hap
  ihave #Hinvs0 := Hinvs
  iunfold srvKVInvsOff at Hinvs0
  icases Hinvs0 with ⟨-, -, -, -, %Hew, -⟩
  have : ∀ l, Persistent (E.Nx l) := Hew.2.1.1
  iunfold v3rpc.putApplied at Hap
  icases Hap with ⟨%hm, %x, %x', %l, %skip, %Hst, Hout, #Hrt, #Hcert, Htok, #Hwit, #Hcok, #Hrcpt, %Hwf, HQv⟩
  imod srvKVInvs_logIn E γr w x'.log $$ Hinvs Hpin Hcok with %Hin'
  have Hin := Hin'.prefix (applyStep_prefix _ _ x x' _ Hst.1)
  have Hs := mvcc.stateAfter_in Hin
  imodintro
  isplitl [Hout Htok HQv]
  · iunfold v3rpc.putApplied
    iexists hm, x, x', l, skip
    iframe Hout Htok HQv Hrt Hcert Hwit Hcok Hrcpt
    isplitr
    · ipureintro; exact Hst
    ipureintro; exact Hwf
  iintro !> %c #Hc
  iunfold EtcdPb.putRespRoC at Hc
  icases Hc with ⟨-, Hs', #Hpb, -⟩
  iunfold EtcdPb.putRespSubs at Hs'
  icases Hs' with ⟨%ph, %pk, #HH, #HP, #Hoh, #Hok⟩
  iunfold txn.putRespRt at Hrt
  icases Hrt with ⟨#Hpb0, %h, %pk0, #HH0, #Hpbh, #HP0, #Hok0⟩
  ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ HH HH0
  ihave %e2 := typedPointsto_agree_wand _ _ _ _ _ $$ HP HP0
  subst e1 e2
  ihave %hu := pbMsg_uf_agree _ resp _ _ $$ Hpb Hpb0
  ihave %hh := optHdr_uf_nil ph c.header $$ Hpbh Hoh
  ihave #Hf1 := EtcdPb.optKv_fz pk c.prevKv $$ Hok
  ihave #Hf2 := EtcdPb.optKv_fz pk _ $$ Hok0
  ihave %hk := EtcdPb.optKvFz_agree pk _ _ $$ Hf1 Hf2
  ipureintro
  apply putResp_le_kvReplyMax w n c ⟨hu, hh⟩
  intro k hkc
  rw [hkc] at hk
  split at hk
  · cases hf : mvcc.findKey o.key (mvcc.stateAfter x.log) with
    | none => rw [hf] at hk; simp at hk
    | some v =>
      rw [hf] at hk
      simp only [Option.map_some, Option.some.injEq] at hk
      subst hk
      exact kvIn_kvCOf w v (findKey_in o.key Hs v hf)
  · simp at hk

/-- **A successful `DeleteRange`'s reply is at most `kvReplyMax w n`** (as `putApplied_replyLe`): its previous
key-values the deleted range of the state (a sublist of it: at most `w.keys.length`, each within the workload). -/
theorem deleteApplied_replyLe (E : apply.AEnv GF) (γr γw : ReadNames) (F : mvcc.Log) (o : OpFull)
    (Q : KVState → IProp GF) (resp : Loc) (r : w64) (w : KVWl) (n : Nat) :
    ⊢ srvKVInvsOff E γr -∗ kvWlIs γr.kv (some w) -∗ v3rpc.deleteApplied E γw F o Q resp r ={⊤}=∗
      v3rpc.deleteApplied E γw F o Q resp r ∗
      □ ∀ c : EtcdPb.DelRangeRespC, EtcdPb.delRangeRespRoC resp c -∗
        ⌜EtcdPb.delRangeRespSize c ≤ kvReplyMax w n⌝ := by
  iintro #Hinvs #Hpin Hap
  ihave #Hinvs0 := Hinvs
  iunfold srvKVInvsOff at Hinvs0
  icases Hinvs0 with ⟨-, -, -, -, %Hew, -⟩
  have : ∀ l, Persistent (E.Nx l) := Hew.2.1.1
  iunfold v3rpc.deleteApplied at Hap
  icases Hap with ⟨%hm, %rq', %op', %x, %x', %l, %skip, %Hst, Hout, #Hrt, #Hcert, Htok, #Hwit, #Hcok, #Hrcpt,
    %Hwf, HQv⟩
  imod srvKVInvs_logIn E γr w x'.log $$ Hinvs Hpin Hcok with %Hin'
  have Hin := Hin'.prefix (applyStep_prefix _ _ x x' _ Hst.2.2.2.1)
  have Hs := mvcc.stateAfter_in Hin
  have Hlen := mvcc.stateAfter_length_le Hin
  imodintro
  isplitl [Hout Htok HQv]
  · iunfold v3rpc.deleteApplied
    iexists hm, rq', op', x, x', l, skip
    iframe Hout Htok HQv Hrt Hcert Hwit Hcok Hrcpt
    isplitr
    · ipureintro; exact Hst
    ipureintro; exact Hwf
  iintro !> %c #Hc
  iunfold EtcdPb.delRangeRespRoC at Hc
  icases Hc with ⟨-, Hs', #Hpb, -⟩
  iunfold EtcdPb.delRangeRespSubs at Hs'
  icases Hs' with ⟨%ph, %ss, %ps, #HH, -, #HS, #HL, #Hoh, #Hks⟩
  iunfold txn.delRangeRespRt at Hrt
  icases Hrt with ⟨#Hpb0, %h, %ss0, %ps0, #HH0, #Hpbh, #HS0, #HL0, #Hks0⟩
  ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ HH HH0
  ihave %e2 := typedPointsto_agree_wand _ _ _ _ _ $$ HS HS0
  subst e1 e2
  ihave %e3 := ownSlice_agree _ _ _ _ _ $$ HL HL0
  subst e3
  ihave %hu := pbMsg_uf_agree _ resp _ _ $$ Hpb Hpb0
  ihave %hh := optHdr_uf_nil ph c.header $$ Hpbh Hoh
  ihave #Hf1 := EtcdPb.kvsRoC_fz ps c.prevKvs $$ Hks
  ihave #Hf2 := EtcdPb.kvsRoC_fz ps _ $$ Hks0
  ihave %hk := EtcdPb.kvsFz_agree ps _ _ $$ Hf1 Hf2
  ipureintro
  -- the previous key-values: a sublist of the state's
  have hsub : (if op'.base.prevKV then rangeIn (mvcc.stateAfter x.log) op' else []).Sublist
      (mvcc.stateAfter x.log) := by
    split
    · exact List.filter_sublist
    · exact List.nil_sublist _
  apply delRangeResp_le_kvReplyMax w n c ⟨hu, hh⟩
  · intro k hkm
    rw [hk] at hkm
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hkm
    exact kvIn_kvCOf w v (Hs v (hsub.subset hv))
  · rw [hk, List.length_map]
    exact Nat.le_trans hsub.length_le Hlen

/-- **A successful `Compact`'s reply is at most `kvReplyMax w n`** (at most a header's record, any workload): from
`compactOut`'s runtime cells (both levels' hidden cells with no unknown fields), any frozen content at the response
has none. -/
theorem compactResp_replyLe (resp h : Loc) (w : KVWl) (n : Nat) :
    ⊢ pbMsg (GF := GF) etcdserverpb.CompactionResponse resp [] -∗
      structFieldRef etcdserverpb.CompactionResponse go!"Header" resp ↦□ h -∗
      pbMsg etcdserverpb.ResponseHeader h [] -∗
      □ ∀ c : EtcdPb.CompactRespC, EtcdPb.compactRespRoC resp c -∗
        ⌜EtcdPb.compactRespSize c ≤ kvReplyMax w n⌝ := by
  iintro #Hpb0 #HH0 #Hpbh !> %c #Hc
  iunfold EtcdPb.compactRespRoC at Hc
  icases Hc with ⟨-, Hs', #Hpb, -⟩
  iunfold EtcdPb.compactRespSubs at Hs'
  icases Hs' with ⟨%ph, #HH, #Hoh⟩
  ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ HH HH0
  subst e1
  ihave %hu := pbMsg_uf_agree _ resp _ _ $$ Hpb Hpb0
  ihave %hh := optHdr_uf_nil ph c.header $$ Hpbh Hoh
  ipureintro
  exact compactResp_le_kvReplyMax w n c ⟨hu, hh⟩

/-! ## Range and read-only Txn -/

/-- A frozen key-value and a read-only view of the same cells agree on the key and the value. -/
theorem kvRoC_kvIs_kv (p : Loc) (k : EtcdPb.KvC) (v : EtcdKv) :
    EtcdPb.kvRoC (GF := GF) p k ⊢ txn.kvIs p v -∗ ⌜k.key = v.key ∧ k.value = v.value⌝ := by
  unfold EtcdPb.kvRoC EtcdPb.kvCells EtcdPb.kvFields txn.kvIs
  iintro ⟨-, ⟨%ks, %vs, ⟨#H1, -, -, -, #H5, -⟩, #Hk, #Hv⟩, -, -⟩
    ⟨%ks', %vs', #K, #KS, -, -, -, #V, #VS, -, -⟩
  ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ H1 K
  subst e1
  ihave %e2 := ownSlice_agree _ _ _ _ _ $$ Hk KS
  ihave %e3 := typedPointsto_agree_wand _ _ _ _ _ $$ H5 V
  subst e3
  ihave %e4 := ownSlice_agree _ _ _ _ _ $$ Hv VS
  ipureintro; exact ⟨e2, e4⟩

/-- Frozen key-values and a read-only view of the same cells agree on the keys and the values, in order. -/
theorem kvsRoC_kvsIs_kv : ∀ (ps : List Loc) (cs : List EtcdPb.KvC) (kvs : List EtcdKv),
    ([∗list] p;k ∈ ps;cs, EtcdPb.kvRoC (GF := GF) p k) ⊢ txn.kvsIs ps kvs -∗
      ⌜List.Forall₂ (fun k v => k.key = v.key ∧ k.value = v.value) cs kvs⌝
  | [], [], kvs => by
    iintro - Hk
    unfold txn.kvsIs
    icases Hk with ⟨%Hl, -⟩
    ipureintro
    have : kvs = [] := List.eq_nil_of_length_eq_zero (by simpa using Hl.symm)
    subst this; exact .nil
  | p :: ps, k :: cs, kvs => by
    iintro ⟨#Hp, #Ht⟩ #Hk
    unfold txn.kvsIs
    icases Hk with ⟨%Hl, #Hk⟩
    cases kvs with
    | nil => simp at Hl
    | cons v vs =>
      ihave #Hv := Hk $$ %0 %p %v %(by simp) %(by simp)
      ihave %h1 := kvRoC_kvIs_kv p k v $$ Hp Hv
      ihave #Hvs : txn.kvsIs ps vs $$ []
      · unfold txn.kvsIs
        isplitr
        · ipureintro; simpa using Hl
        imodintro
        iintro %i %q %u %Hq %Hu
        ihave H1 := Hk $$ %(i + 1) %q %u %(by simpa using Hq) %(by simpa using Hu)
        iexact H1
      ihave %h2 := kvsRoC_kvsIs_kv ps cs vs $$ Ht Hvs
      ipureintro; exact .cons h1 h2
  | [], _ :: _, _ => by
    iintro H -
    ihave %h := BigSepL2.bigSepL2_length $$ H
    simp at h
  | _ :: _, [], _ => by
    iintro H -
    ihave %h := BigSepL2.bigSepL2_length $$ H
    simp at h

/-- **A successful `Range`'s reply is at most `kvReplyMax w n`** (the pin at `some w`): any frozen content at the
post's response (`rangeRespRoC`, as the registered `send` holds it) has no unknown fields (the runtime cells,
`txn.rangeRespRt`) and its key-values the server's answer of a state of the certified log (within the workload:
`srvKVInvs_logIn`), so at most `w.keys.length` of them, each within its bounds. The post is given back. -/
theorem rangeAnsOkM_replyLe (on : Bool) (E : apply.AEnv GF) (γr γq : ReadNames) (c : w64) (F : mvcc.Log)
    (o : OpFull) (resp : Loc) (r : w64) (Q : List EntryModel → IProp GF) (w : KVWl) (n : Nat) :
    ⊢ srvKVInvsOff E γr -∗ kvWlIs γr.kv (some w) -∗ v3rpc.rangeAnsOkM on E γq c F o resp r Q ={⊤}=∗
      v3rpc.rangeAnsOkM on E γq c F o resp r Q ∗
      □ ∀ cc : EtcdPb.RangeRespC, EtcdPb.rangeRespRoC resp cc -∗
        ⌜EtcdPb.rangeRespSize cc ≤ kvReplyMax w n⌝ := by
  iintro #Hinvs #Hpin Hans
  ihave #Hinvs0 := Hinvs
  iunfold srvKVInvsOff at Hinvs0
  icases Hinvs0 with ⟨-, -, -, -, %Hew, -⟩
  have : ∀ l, Persistent (E.Nx l) := Hew.2.1.1
  iunfold v3rpc.rangeAnsOkM at Hans
  icases Hans with ⟨%log, #Hlb, #Hnx, Hch, %Hwf, Hs1, Hs2, #Hres, #Hrt⟩
  imod srvKVInvs_logIn E γr w log $$ Hinvs Hpin Hnx with %Hin
  imodintro
  isplitl [Hch Hs1 Hs2]
  · iunfold v3rpc.rangeAnsOkM
    iexists log
    iframe Hlb Hnx Hch Hs1 Hs2 Hres Hrt
    ipureintro; exact Hwf
  iintro !> %cc #Hc
  icases Hres with ⟨%crev, #Hres⟩
  iunfold txn.rangeResult at Hres
  icases Hres with (⟨-, %ef, -, %Heq⟩ | ⟨-, #He⟩ | ⟨-, %kvs, %more, #Hrr, %Hok⟩ | ⟨-, %ec, -, %Heq⟩)
  · cases Heq
  · ihave %He' := mvcc.rangeKeysErr_ne_nil _ $$ He
    exact absurd rfl He'
  rotate_left
  · cases Heq
  iunfold txn.rangeResponseIs at Hrr
  icases Hrr with ⟨-, %h, %sl, %ps, -, -, -, #HS, #HL, #HK, -, -⟩
  iunfold txn.rangeRespRt at Hrt
  icases Hrt with ⟨#Hpb0, %h0, %sl0, %ps0, %cs, #HH0, #Hpbh, #HS0, #HL0, #Hok0, %Hcu⟩
  iunfold EtcdPb.rangeRespRoC at Hc
  icases Hc with ⟨-, Hs', #Hpb, -⟩
  iunfold EtcdPb.rangeRespSubs at Hs'
  icases Hs' with ⟨%ph, %ss, %ps1, #HH1, #HS1, #HL1, -, -, #Hoh, #Hks⟩
  ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ HS HS0
  ihave %e2 := typedPointsto_agree_wand _ _ _ _ _ $$ HS1 HS0
  subst e1 e2
  ihave %e3 := ownSlice_agree _ _ _ _ _ $$ HL HL0
  ihave %e4 := ownSlice_agree _ _ _ _ _ $$ HL1 HL0
  subst e3 e4
  ihave %e5 := typedPointsto_agree_wand _ _ _ _ _ $$ HH1 HH0
  subst e5
  ihave %hu := pbMsg_uf_agree _ resp _ _ $$ Hpb Hpb0
  ihave %hh := optHdr_uf_nil ph cc.header $$ Hpbh Hoh
  ihave #Hf1 := EtcdPb.kvsRoC_fz _ cc.kvs $$ Hks
  ihave #Hf2 := EtcdPb.kvsRoC_fz _ cs $$ Hok0
  ihave %hkc := EtcdPb.kvsFz_agree _ _ _ $$ Hf1 Hf2
  ihave %Hfa := kvsRoC_kvsIs_kv _ cs kvs $$ Hok0 HK
  ipureintro
  obtain ⟨hl, hin⟩ := srvRangeOk_in o _ kvs more (mvcc.stateAt_in Hin _) Hok
  have Hsl := mvcc.stateAt_length_le Hin (sint.nat (mvcc.rangeRev (W64 ((log.length : Int) - 1)) o.base.rev))
  apply rangeResp_le_kvReplyMax w n cc ⟨hu, hh⟩
  · intro k hk
    rw [hkc] at hk
    obtain ⟨v, hv, he1, he2⟩ := forall₂_mem Hfa k hk
    have := hin v hv
    exact ⟨by rw [he1]; exact w.length_le_keyMax this.1, by rw [he2]; exact this.2, Hcu k hk⟩
  · rw [hkc, Hfa.length_eq]; exact Nat.le_trans hl Hsl

/-- **A frozen element answering a get is flat within the bounds** (its key-values those of the get's answer). -/
theorem respOpRoC_get_flat (km vm N : Nat) (s0 : List EtcdKv) (rv : w64) (s : List EtcdKv) (o : OpFull)
    (sel : List EtcdKv) (n : Nat) (p : Loc) (c : EtcdPb.RespOpC)
    (hsel : ∀ kvs : List EtcdKv,
      (∃ kvs', rangeKvsOk o sel kvs' ∧ kvs = kvs'.map (txn.leaseZ (txn.fastKeysOnly o))) →
      kvs.length ≤ N ∧ ∀ v ∈ kvs, v.key.length ≤ km ∧ v.value.length ≤ vm) :
    txn.responseOpIs (GF := GF) false s0 rv s p (.get o) (.range sel n) ⊢ EtcdPb.respOpRoC p c -∗
      ⌜EtcdPb.respOpUfNil c → EtcdPb.respOpFlatIn km vm N c⌝ := by
  simp only [txn.responseOpIs, ↓reduceIte, Bool.false_eq_true]
  iintro #H #Hc
  icases H with ⟨%Hn, %u, %w, %r, #Hu0, %Hu, #Hw, %rev, %kvs, %more, #Hrr, %Hk⟩
  subst Hu
  rcases c with ⟨oc, uf⟩
  simp only [EtcdPb.respOpRoC]
  icases Hc with ⟨-, ⟨%iv, #Hiv, #Ho⟩, -, -⟩
  ihave %e := typedPointsto_agree_wand _ _ _ _ _ $$ Hu0 Hiv
  subst e
  rcases oc with _ | (rc | pc | dc | tc)
  · simp only [EtcdPb.respOpURo]
    icases Ho with %h
    simp at h
  · simp only [EtcdPb.respOpURo]
    icases Ho with ⟨%w', %q, ⟨%h1, -⟩, #Hq, #Hrc⟩
    obtain ⟨-, hw⟩ := EtcdPb.mkOk_inj (sem := sem) h1
    subst hw
    ihave %e2 := typedPointsto_agree_wand _ _ _ _ _ $$ Hw Hq
    subst e2
    iunfold EtcdPb.rangeRespRoC at Hrc
    icases Hrc with ⟨-, Hs', -, -⟩
    iunfold EtcdPb.rangeRespSubs at Hs'
    icases Hs' with ⟨%ph, %ss, %ps1, -, #HS1, #HL1, -, -, -, #Hks⟩
    iunfold txn.rangeResponseIs at Hrr
    icases Hrr with ⟨-, %h, %sl, %ps, -, -, -, #HS, #HL, #HK, -, -⟩
    ihave %e3 := typedPointsto_agree_wand _ _ _ _ _ $$ HS1 HS
    subst e3
    ihave %e4 := ownSlice_agree _ _ _ _ _ $$ HL1 HL
    subst e4
    ihave %Hf := kvsRoC_kvsIs_kv ps1 rc.kvs kvs $$ Hks HK
    ipureintro
    intro hu
    obtain ⟨hl, hin⟩ := hsel kvs Hk.1
    simp only [EtcdPb.respOpUfNil] at hu
    simp only [EtcdPb.respOpFlatIn]
    refine ⟨hu.1, hu.2.1, by rw [Hf.length_eq]; exact hl, ?_⟩
    intro k hk
    obtain ⟨v, hv, he1, he2⟩ := forall₂_mem Hf k hk
    exact ⟨by rw [he1]; exact (hin v hv).1, by rw [he2]; exact (hin v hv).2, hu.2.2 k hk⟩
  · simp only [EtcdPb.respOpURo]
    icases Ho with ⟨%w', %q, ⟨%h1, -⟩, -, -⟩
    obtain ⟨hT, -⟩ := EtcdPb.mkOk_inj (sem := sem) h1
    respOp_ty_absurd hT
  · simp only [EtcdPb.respOpURo]
    icases Ho with ⟨%w', %q, ⟨%h1, -⟩, -, -⟩
    obtain ⟨hT, -⟩ := EtcdPb.mkOk_inj (sem := sem) h1
    respOp_ty_absurd hT
  · simp only [EtcdPb.respOpURo]
    icases Ho with ⟨%w', %q, ⟨%h1, -⟩, -, -⟩
    obtain ⟨hT, -⟩ := EtcdPb.mkOk_inj (sem := sem) h1
    respOp_ty_absurd hT

/-- **Frozen elements answering a run of gets, each of the key-values `H` gives its revision, are flat within the
bounds**, one per get. -/
theorem respOpsRoC_gets_flat (km vm N : Nat) (s0 : List EtcdKv) (rv : w64) (s : List EtcdKv)
    (H : w64 → List EtcdKv)
    (hs : ∀ (o : OpFull) (kvs : List EtcdKv),
      (∃ kvs', rangeKvsOk o (rangeSel (H o.base.rev) o) kvs' ∧ kvs = kvs'.map (txn.leaseZ (txn.fastKeysOnly o))) →
      kvs.length ≤ N ∧ ∀ v ∈ kvs, v.key.length ≤ km ∧ v.value.length ≤ vm)
    {ops : List TxnOp} {rs : List TxnOpResult}
    (h : List.Forall₂ (fun op res => ∃ o, op = .get o ∧ ∃ n, res = .range (rangeSel (H o.base.rev) o) n) ops rs) :
    ∀ (ps : List Loc) (cs : List EtcdPb.RespOpC),
    txn.responseOpsIs (GF := GF) false s0 rv s ps ops rs ⊢ EtcdPb.respOpsRoC ps cs -∗
      ⌜cs.length = ops.length ∧ (EtcdPb.respOpsUfNil cs → ∀ c ∈ cs, EtcdPb.respOpFlatIn km vm N c)⌝ := by
  induction h with
  | nil =>
    intro ps cs
    cases ps <;> cases cs
    · iintro - -; ipureintro; simp
    · simp only [EtcdPb.respOpsRoC]; iintro - H; iexfalso; iexact H
    · iintro H; iunfold txn.responseOpsIs at H; iexfalso; iexact H
    · iintro H; iunfold txn.responseOpsIs at H; iexfalso; iexact H
  | cons hab t ih =>
    obtain ⟨o, rfl, n, rfl⟩ := hab
    intro ps cs
    cases ps with
    | nil => iintro H; iunfold txn.responseOpsIs at H; iexfalso; iexact H
    | cons p ps =>
      cases cs with
      | nil => simp only [EtcdPb.respOpsRoC]; iintro - H; iexfalso; iexact H
      | cons c cs =>
        simp only [EtcdPb.respOpsRoC]
        iintro #H ⟨#Hc1, #Hc2⟩
        iunfold txn.responseOpsIs at H
        simp only [txn.srvOp, txn.applyChanges_nil']
        icases H with ⟨#H1, #H2⟩
        ihave %a := respOpRoC_get_flat km vm N s0 rv s o (rangeSel (H o.base.rev) o) n p c (hs o) $$ H1 Hc1
        ihave %b := ih ps cs $$ H2 Hc2
        ipureintro
        refine ⟨by simp [b.1], fun hu c' hc' => ?_⟩
        simp only [EtcdPb.respOpsUfNil] at hu
        rcases List.mem_cons.1 hc' with rfl | hc'
        · exact a hu.1
        · exact b.2 hu.2 c' hc'

/-- **A successful read-only `Txn`'s reply is at most `kvReplyMax w n`** (the pin at `some w`; the handler's own
checks: the transaction read-only, each branch at most `n` operations, `txnBranches_le_of_check`): any frozen
content at the post's response (`txnRespRoC`, as the registered `send` holds it) has no unknown fields at its top
level (the runtime cells, `txn.txnRespRt`) and its members' size is that of the frozen elements of the runtime cells
(`respOpsFz_agree`), each a get's answer of the certified log's state, flat within the workload's bounds
(`txn.respsRt`'s `respOpsUfNil`). The post is given back. -/
theorem txnReadAnsM_replyLe (on : Bool) (E : apply.AEnv GF) (γr γq : ReadNames) (c : w64) (F : mvcc.Log)
    (t : TxnModel) (Q : List EntryModel → IProp GF) (resp : Loc) (r : w64) (w : KVWl) (n : Nat)
    (hro : txn.txnReadonly t = true)
    (hn : t.thenOps.length ≤ n ∧ t.elseOps.length ≤ n) :
    ⊢ srvKVInvsOff E γr -∗ kvWlIs γr.kv (some w) -∗ v3rpc.txnReadAnsM on E γq c F t Q resp r ={⊤}=∗
      v3rpc.txnReadAnsM on E γq c F t Q resp r ∗
      □ ∀ cc : EtcdPb.TxnRespC, EtcdPb.txnRespRoC resp cc -∗ ⌜EtcdPb.txnRespSize cc ≤ kvReplyMax w n⌝ := by
  iintro #Hinvs #Hpin Hans
  ihave #Hinvs0 := Hinvs
  iunfold srvKVInvsOff at Hinvs0
  icases Hinvs0 with ⟨-, -, -, -, %Hew, -⟩
  have : ∀ l, Persistent (E.Nx l) := Hew.2.1.1
  iunfold v3rpc.txnReadAnsM at Hans
  icases Hans with ⟨%log, #Hlb, #Hnx, Hch, %Hwf, Hs1, Hs2, #Hres, #Hrt⟩
  imod srvKVInvs_logIn E γr w log $$ Hinvs Hpin Hnx with %Hin
  imodintro
  isplitl [Hch Hs1 Hs2]
  · iunfold v3rpc.txnReadAnsM
    iexists log
    iframe Hlb Hnx Hch Hs1 Hs2 Hres Hrt
    ipureintro; exact Hwf
  simp only [EtcdPb.txnRespRoC_eq]
  iintro !> %cc #Hc
  iunfold txn.txnResponseIs at Hres
  icases Hres with ⟨-, Hf⟩
  iunfold txn.txnRespFieldsIs at Hf
  icases Hf with ⟨%h, -, -, -, -, Hrs⟩
  iunfold txn.respsIs at Hrs
  icases Hrs with ⟨%sl, %ps, #Hsl, #Hps, #Hops⟩
  iunfold txn.txnRespRt at Hrt
  icases Hrt with ⟨#Hpb0, %h0, #HH0, #Hpbh, #Hrst⟩
  iunfold txn.respsRt at Hrst
  icases Hrst with ⟨%sl', %ps', %cs, #Hsl', #Hps', #Hcs, %Hcu⟩
  ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ Hsl Hsl'
  subst e1
  ihave %e2 := ownSlice_agree _ _ _ _ _ $$ Hps Hps'
  subst e2
  icases Hc with ⟨-, Hs', #Hpb, -⟩
  iunfold EtcdPb.txnRespSubs at Hs'
  icases Hs' with ⟨%ph, %s3, %ps3, #HH3, #Hoh, -, #HS3, #HL3, #Hcs3⟩
  ihave %e3 := typedPointsto_agree_wand _ _ _ _ _ $$ HH3 HH0
  subst e3
  ihave %e4 := typedPointsto_agree_wand _ _ _ _ _ $$ HS3 Hsl
  subst e4
  ihave %e5 := ownSlice_agree _ _ _ _ _ $$ HL3 Hps
  subst e5
  ihave %hu := pbMsg_uf_agree _ resp _ _ $$ Hpb Hpb0
  ihave %hh := optHdr_uf_nil ph cc.header $$ Hpbh Hoh
  ihave #Fz1 := EtcdPb.respOpsRoC_fz ps3 cc.responses $$ Hcs3
  ihave #Fz2 := EtcdPb.respOpsRoC_fz ps3 cs $$ Hcs
  ihave %hsz := EtcdPb.respOpsFz_agree ps3 cc.responses cs $$ Fz1 Fz2
  -- the run: every operation a get, answered at the certified log's state
  have Hs : ∀ rev : w64, ∀ v ∈ txn.logRead log rev, mvcc.KvIn w.keys w.valMax v := by
    intro rev; unfold txn.logRead; split
    · exact mvcc.stateAfter_in Hin
    · exact mvcc.stateAt_in Hin _
  have Hsl : ∀ rev : w64, (txn.logRead log rev).length ≤ w.keys.length := by
    intro rev; unfold txn.logRead; split
    · exact mvcc.stateAfter_length_le Hin
    · exact mvcc.stateAt_length_le Hin _
  have hF : List.Forall₂ (fun op res => ∃ o, op = .get o ∧
        ∃ n, res = .range (rangeSel (txn.logRead log o.base.rev) o) n)
      (t.branch (txn.srvRunTxn (W64 (log.length : Int)) (mvcc.stateAfter log) t).1) (txn.logRes log t) :=
    logRes_gets log t hro
  have hsel : ∀ (o : OpFull) (kvs : List EtcdKv),
      (∃ kvs', rangeKvsOk o (rangeSel (txn.logRead log o.base.rev) o) kvs' ∧
        kvs = kvs'.map (txn.leaseZ (txn.fastKeysOnly o))) →
      kvs.length ≤ w.keys.length ∧ ∀ v ∈ kvs, v.key.length ≤ w.keyMax ∧ v.value.length ≤ w.valMax := by
    intro o kvs hk
    obtain ⟨hl, hin⟩ := rangeKvsOk_in o _ kvs (Hs _) hk
    exact ⟨Nat.le_trans hl (Hsl _), fun v hv => ⟨w.length_le_keyMax (hin v hv).1, (hin v hv).2⟩⟩
  ihave %hfl := respOpsRoC_gets_flat w.keyMax w.valMax w.keys.length (mvcc.stateAfter log)
    (W64 (log.length : Int)) (mvcc.stateAfter log) (txn.logRead log) hsel hF ps3 cs
    $$ Hops Hcs
  ipureintro
  have h1 := EtcdPb.optHdrSize_le cc.header hh
  have h2 := EtcdPb.txnBoolSize_le cc.succeeded
  have h3 := EtcdPb.respOpsSize_le_flat cs (hfl.2 Hcu)
  have h4 : cs.length ≤ n := by
    rw [hfl.1]; unfold TxnModel.branch; split
    · exact hn.1
    · exact hn.2
  have h5 := Nat.mul_le_mul_right (EtcdPb.msgLen (EtcdPb.respOpFlatMax w.keyMax w.valMax w.keys.length)) h4
  have h6 := kvReplyMax_txn w n
  rw [EtcdPb.txnRespSize_eq, hu, List.length_nil, hsz]
  unfold EtcdPb.hdrOptSize
  omega

/-! ## The writing Txn -/

/-- **A sorted state within the workload has at most `w.keys.length` key-values** (its keys distinct, each in
`w.keys`; `mvcc.stateAfter_length_le`'s argument). -/
theorem sorted_in_length_le (w : KVWl) (s : List EtcdKv) (hs : s.Pairwise etcdKvLess)
    (hin : ∀ v ∈ s, mvcc.KvIn w.keys w.valMax v) : s.length ≤ w.keys.length := by
  have hnd := mvcc.sorted_keys_nodup _ hs
  have hsub : s.map EtcdKv.key ⊆ w.keys := by
    intro k hk
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hk
    exact (hin v hv).1
  have := List.Nodup.length_le_of_subset hnd hsub
  rwa [List.length_map] at this

/-- **An applied writing transaction commits the server's run** (`client/v3`'s `kvs_txn_applied_log`, restated
where the server needs it). -/
theorem txnApplied_log (tw : txn.TxnModelW) (t' : TxnModel) (hm : apply.HeaderModel) (rq' : apply.IRRModel)
    (x x' : apply.ApplyKV) (l : mvcc.Log) (skip : Bool)
    (hw : rq' = apply.withHeader (irrTxn tw) hm) (ht : rq'.txn = some t')
    (h : apply.applyStep rq' true x x' (.dispatched (.applied l false) skip)) :
    x'.log = mvcc.commitLog x.log
      (txn.srvRunTxn (W64 (x.log.length : Int)) (mvcc.stateAfter x.log) t').2.1 := by
  have hk : apply.dispatchKind rq' = .txn := by
    rw [hw]
    simp [apply.dispatchKind, apply.withHeader, irrTxn, apply.irrEmpty]
  obtain ⟨-, hd, hl, -⟩ := h
  rw [hl]
  unfold apply.dispatchStep at hd
  rw [hk] at hd
  simp only [apply.preV3Kind, apply.storeKind, Bool.false_eq_true, false_or] at hd
  have hb := chainStep_applied_backend x.chain hd
  unfold apply.backendStep at hb
  rw [hk] at hb
  obtain ⟨t'', ht'', ⟨hb, -⟩ | ⟨hb, -⟩⟩ := hb
  · cases hb
  · rw [ht] at ht''
    cases ht''
    cases hb
    rfl

/-- **A frozen element answering a put is flat within the workload** (the shared view's previous key-value none or
the key's entry of the state `s` the put ran on, a state within the workload). -/
theorem respOpRoC_put_flat (w : KVWl) (s : List EtcdKv) (k : GoString) (p wl r : Loc) (u : GoInterface)
    (c : EtcdPb.RespOpC) (hin : ∀ v ∈ s, mvcc.KvIn w.keys w.valMax v) :
    (structFieldRef etcdserverpb.ResponseOp go!"Response" p ↦□ u : IProp GF) ⊢
      ⌜u = interface.mkOk (go.GoType.PointerType etcdserverpb.ResponseOp_ResponsePut.ty) #wl⌝ -∗
      structFieldRef etcdserverpb.ResponseOp_ResponsePut go!"ResponsePut" wl ↦□ r -∗
      (∃ (rev : w64) (prev : Option EtcdKv), txn.putResponseIs r rev prev ∗
        ⌜prev = none ∨ prev = mvcc.findKey k s⌝) -∗
      EtcdPb.respOpRoC p c -∗
      ⌜EtcdPb.respOpUfNil c → EtcdPb.respOpFlatIn w.keyMax w.valMax w.keys.length c⌝ := by
  iintro #Hu0 %Hu #Hw #⟨%rev, %prev, #Hrr, %Hprev⟩ #Hc
  subst Hu
  rcases c with ⟨oc, uf⟩
  simp only [EtcdPb.respOpRoC]
  icases Hc with ⟨-, ⟨%iv, #Hiv, #Ho⟩, -, -⟩
  ihave %e := typedPointsto_agree_wand _ _ _ _ _ $$ Hu0 Hiv
  subst e
  rcases oc with _ | (rc | pc | dc | tc)
  · simp only [EtcdPb.respOpURo]
    icases Ho with %h
    simp at h
  · simp only [EtcdPb.respOpURo]
    icases Ho with ⟨%w', %q, ⟨%h1, -⟩, -, -⟩
    obtain ⟨hT, -⟩ := EtcdPb.mkOk_inj (sem := sem) h1
    respOp_ty_absurd hT
  · simp only [EtcdPb.respOpURo]
    icases Ho with ⟨%w', %q, ⟨%h1, -⟩, #Hq, #Hpc⟩
    obtain ⟨-, hw⟩ := EtcdPb.mkOk_inj (sem := sem) h1
    subst hw
    ihave %e2 := typedPointsto_agree_wand _ _ _ _ _ $$ Hw Hq
    subst e2
    iunfold EtcdPb.putRespRoC at Hpc
    icases Hpc with ⟨-, Hs', -, -⟩
    iunfold EtcdPb.putRespSubs at Hs'
    icases Hs' with ⟨%ph, %pk, -, #HP, -, #Hok⟩
    iunfold txn.putResponseIs at Hrr
    icases Hrr with ⟨-, %h, %pk0, -, -, -, #HP0, #Hm⟩
    ihave %e3 := typedPointsto_agree_wand _ _ _ _ _ $$ HP HP0
    subst e3
    ihave %Hag : ⌜∀ k', pc.prevKv = some k' → ∃ v, prev = some v ∧ k'.key = v.key ∧ k'.value = v.value⌝ $$ []
    · cases hpk : pc.prevKv with
      | none => ipureintro; intro k' h'; cases h'
      | some k' =>
        simp only [EtcdPb.optKv]
        cases prev with
        | none =>
          icases Hm with %Hn
          iunfold EtcdPb.kvRoC at Hok
          icases Hok with ⟨%Hn', -⟩
          exact absurd Hn Hn'
        | some v =>
          icases Hm with ⟨-, #Hkv⟩
          ihave %Hkk := kvRoC_kvIs_kv pk k' v $$ Hok Hkv
          ipureintro
          intro k'' h''
          cases h''
          exact ⟨v, rfl, Hkk⟩
    ipureintro
    intro hu
    simp only [EtcdPb.respOpUfNil] at hu
    simp only [EtcdPb.respOpFlatIn]
    refine ⟨hu.1, hu.2.1, fun k' hk' => ?_⟩
    obtain ⟨v, hv, h1, h2⟩ := Hag k' hk'
    have hvin : mvcc.KvIn w.keys w.valMax v := by
      rcases Hprev with h | h
      · rw [h] at hv; cases hv
      · rw [h] at hv; exact findKey_in k hin v hv
    exact ⟨by rw [h1]; exact w.length_le_keyMax hvin.1, by rw [h2]; exact hvin.2, hu.2.2 k' hk'⟩
  · simp only [EtcdPb.respOpURo]
    icases Ho with ⟨%w', %q, ⟨%h1, -⟩, -, -⟩
    obtain ⟨hT, -⟩ := EtcdPb.mkOk_inj (sem := sem) h1
    respOp_ty_absurd hT
  · simp only [EtcdPb.respOpURo]
    icases Ho with ⟨%w', %q, ⟨%h1, -⟩, -, -⟩
    obtain ⟨hT, -⟩ := EtcdPb.mkOk_inj (sem := sem) h1
    respOp_ty_absurd hT

/-- **A frozen element answering a delete is flat within the workload** (the shared view's previous key-values the
deleted range of the state `s` the delete ran on, if requested: a sublist of a sorted state within the workload). -/
theorem respOpRoC_delete_flat (w : KVWl) (s : List EtcdKv) (o : OpFull) (n : Nat) (p : Loc) (c : EtcdPb.RespOpC)
    (hs : s.Pairwise etcdKvLess) (hin : ∀ v ∈ s, mvcc.KvIn w.keys w.valMax v) (s0 : List EtcdKv) (rv : w64) :
    txn.responseOpIs (GF := GF) false s0 rv s p (.delete o) (.delete n) ⊢ EtcdPb.respOpRoC p c -∗
      ⌜EtcdPb.respOpUfNil c → EtcdPb.respOpFlatIn w.keyMax w.valMax w.keys.length c⌝ := by
  simp only [txn.responseOpIs]
  iintro #H #Hc
  icases H with ⟨%Hn, %u, %wl, %r, #Hu0, %Hu, #Hw, %rev, #Hrr⟩
  subst Hu
  rcases c with ⟨oc, uf⟩
  simp only [EtcdPb.respOpRoC]
  icases Hc with ⟨-, ⟨%iv, #Hiv, #Ho⟩, -, -⟩
  ihave %e := typedPointsto_agree_wand _ _ _ _ _ $$ Hu0 Hiv
  subst e
  have hsub : (if o.base.prevKV then rangeIn s o else []).Sublist s := by
    split
    · exact List.filter_sublist
    · exact List.nil_sublist _
  rcases oc with _ | (rc | pc | dc | tc)
  · simp only [EtcdPb.respOpURo]
    icases Ho with %h
    simp at h
  · simp only [EtcdPb.respOpURo]
    icases Ho with ⟨%w', %q, ⟨%h1, -⟩, -, -⟩
    obtain ⟨hT, -⟩ := EtcdPb.mkOk_inj (sem := sem) h1
    respOp_ty_absurd hT
  · simp only [EtcdPb.respOpURo]
    icases Ho with ⟨%w', %q, ⟨%h1, -⟩, -, -⟩
    obtain ⟨hT, -⟩ := EtcdPb.mkOk_inj (sem := sem) h1
    respOp_ty_absurd hT
  · simp only [EtcdPb.respOpURo]
    icases Ho with ⟨%w', %q, ⟨%h1, -⟩, #Hq, #Hdc⟩
    obtain ⟨-, hw⟩ := EtcdPb.mkOk_inj (sem := sem) h1
    subst hw
    ihave %e2 := typedPointsto_agree_wand _ _ _ _ _ $$ Hw Hq
    subst e2
    iunfold EtcdPb.delRangeRespRoC at Hdc
    icases Hdc with ⟨-, Hs', -, -⟩
    iunfold EtcdPb.delRangeRespSubs at Hs'
    icases Hs' with ⟨%ph, %ss, %ps, -, -, #HS, #HL, -, #Hks⟩
    iunfold txn.deleteRangeResponseIs at Hrr
    icases Hrr with ⟨-, %h, %sl, %ps0, -, -, -, -, #HS0, #HL0, #Hkvs⟩
    ihave %e3 := typedPointsto_agree_wand _ _ _ _ _ $$ HS HS0
    subst e3
    ihave %e4 := ownSlice_agree _ _ _ _ _ $$ HL HL0
    subst e4
    ihave %Hf := kvsRoC_kvsIs_kv ps dc.prevKvs _ $$ Hks Hkvs
    ipureintro
    intro hu
    simp only [EtcdPb.respOpUfNil] at hu
    simp only [EtcdPb.respOpFlatIn]
    refine ⟨hu.1, hu.2.1, ?_, ?_⟩
    · rw [Hf.length_eq]
      exact Nat.le_trans hsub.length_le (sorted_in_length_le w s hs hin)
    · intro k hk
      obtain ⟨v, hv, he1, he2⟩ := forall₂_mem Hf k hk
      have := hin v (hsub.subset hv)
      exact ⟨by rw [he1]; exact w.length_le_keyMax this.1, by rw [he2]; exact this.2, hu.2.2 k hk⟩
  · simp only [EtcdPb.respOpURo]
    icases Ho with ⟨%w', %q, ⟨%h1, -⟩, -, -⟩
    obtain ⟨hT, -⟩ := EtcdPb.mkOk_inj (sem := sem) h1
    respOp_ty_absurd hT

/-- **A frozen element answering an operation of the server's run (no nested transaction) is flat within the
workload**, at a sorted state within it. -/
theorem respOpRoC_flat1 (w : KVWl) (s0 : List EtcdKv) (rv : w64) (s : List EtcdKv) (op : TxnOp) (p : Loc)
    (c : EtcdPb.RespOpC) (hop : ∀ cs ts es, op ≠ .txn cs ts es)
    (hs : s.Pairwise etcdKvLess) (hin : ∀ v ∈ s, mvcc.KvIn w.keys w.valMax v) :
    txn.responseOpIs (GF := GF) false s0 rv s p op (txn.srvOp s0 rv s op).2 ⊢ EtcdPb.respOpRoC p c -∗
      ⌜EtcdPb.respOpUfNil c → EtcdPb.respOpFlatIn w.keyMax w.valMax w.keys.length c⌝ := by
  cases op with
  | txn cs ts es => exact absurd rfl (hop cs ts es)
  | get o =>
    simp only [txn.srvOp]
    apply respOpRoC_get_flat
    intro kvs hk
    obtain ⟨hl, hin'⟩ := rangeKvsOk_in o s kvs hin hk
    exact ⟨Nat.le_trans hl (sorted_in_length_le w s hs hin),
      fun v hv => ⟨w.length_le_keyMax (hin' v hv).1, (hin' v hv).2⟩⟩
  | delete o =>
    simp only [txn.srvOp]
    exact respOpRoC_delete_flat w s o _ p c hs hin s0 rv
  | put k v l =>
    simp only [txn.srvOp, txn.responseOpIs]
    iintro #H #Hc
    icases H with ⟨-, %u, %wl, %r, #Hu0, %Hu, #Hw, #Hb⟩
    iapply respOpRoC_put_flat w s k p wl r u c hin $$ Hu0 %Hu Hw Hb Hc
  | putKeep k v =>
    simp only [txn.srvOp, txn.responseOpIs]
    iintro #H #Hc
    icases H with ⟨-, %u, %wl, %r, #Hu0, %Hu, #Hw, #Hb⟩
    iapply respOpRoC_put_flat w s k p wl r u c hin $$ Hu0 %Hu Hw Hb Hc
  | putIgnVal k l =>
    simp only [txn.srvOp, txn.responseOpIs]
    iintro #H #Hc
    icases H with ⟨-, %u, %wl, %r, #Hu0, %Hu, #Hw, #Hb⟩
    iapply respOpRoC_put_flat w s k p wl r u c hin $$ Hu0 %Hu Hw Hb Hc

/-- **Frozen elements answering a flat run of the server are flat within the workload**, one per operation, every
state of the run (`applyChanges rv s` of each prefix's changes) sorted and within the workload. -/
theorem respOpsRoC_flat (w : KVWl) (s0 : List EtcdKv) (rv : w64) :
    ∀ (ops : List TxnOp) (s : List EtcdKv) (ps : List Loc) (cs : List EtcdPb.RespOpC),
    txn.opsFlat ops →
    (∀ i, (mvcc.applyChanges rv s (txn.srvOps s0 rv s (ops.take i)).1).Pairwise etcdKvLess ∧
      ∀ v ∈ mvcc.applyChanges rv s (txn.srvOps s0 rv s (ops.take i)).1, mvcc.KvIn w.keys w.valMax v) →
    txn.responseOpsIs (GF := GF) false s0 rv s ps ops (txn.srvOps s0 rv s ops).2 ⊢ EtcdPb.respOpsRoC ps cs -∗
      ⌜cs.length = ops.length ∧
        (EtcdPb.respOpsUfNil cs → ∀ c ∈ cs, EtcdPb.respOpFlatIn w.keyMax w.valMax w.keys.length c)⌝
  | [], s, ps, cs, _, _ => by
    rw [txn.srvOps_nil]
    cases ps <;> cases cs
    · iintro - -; ipureintro; simp
    · simp only [EtcdPb.respOpsRoC]; iintro - H; iexfalso; iexact H
    · iintro H; iunfold txn.responseOpsIs at H; iexfalso; iexact H
    · iintro H; iunfold txn.responseOpsIs at H; iexfalso; iexact H
  | op :: ops, s, ps, cs, hfl, hst => by
    have h0 := hst 0
    simp only [List.take_zero, txn.srvOps_nil, txn.applyChanges_nil'] at h0
    have hst' : ∀ i,
        (mvcc.applyChanges rv (mvcc.applyChanges rv s (txn.srvOp s0 rv s op).1)
          (txn.srvOps s0 rv (mvcc.applyChanges rv s (txn.srvOp s0 rv s op).1) (ops.take i)).1).Pairwise
          etcdKvLess ∧
        ∀ v ∈ mvcc.applyChanges rv (mvcc.applyChanges rv s (txn.srvOp s0 rv s op).1)
          (txn.srvOps s0 rv (mvcc.applyChanges rv s (txn.srvOp s0 rv s op).1) (ops.take i)).1,
          mvcc.KvIn w.keys w.valMax v := by
      intro i
      have := hst (i + 1)
      rw [List.take_succ_cons, txn.srvOps_cons, txn.applyChanges_append] at this
      exact this
    rw [txn.srvOps_cons]
    cases ps with
    | nil => iintro H; iunfold txn.responseOpsIs at H; iexfalso; iexact H
    | cons p ps =>
      cases cs with
      | nil => simp only [EtcdPb.respOpsRoC]; iintro - H; iexfalso; iexact H
      | cons c cs =>
        simp only [EtcdPb.respOpsRoC]
        iintro #H ⟨#Hc1, #Hc2⟩
        iunfold txn.responseOpsIs at H
        icases H with ⟨#H1, #H2⟩
        ihave %a := respOpRoC_flat1 w s0 rv s op p c (hfl op (List.mem_cons_self ..)) h0.1 h0.2 $$ H1 Hc1
        ihave %b := respOpsRoC_flat w s0 rv ops _ ps cs (fun o ho => hfl o (List.mem_cons_of_mem _ ho)) hst'
          $$ H2 Hc2
        ipureintro
        refine ⟨by simp [b.1], fun hu c' hc' => ?_⟩
        simp only [EtcdPb.respOpsUfNil] at hu
        rcases List.mem_cons.1 hc' with rfl | hc'
        · exact a hu.1
        · exact b.2 hu.2 c' hc'

/-- **A successful writing `Txn`'s reply is at most `kvReplyMax w n`** (auth off, the pin at `some w`; the handler's
own checks: each branch flat and of at most `n` operations, `txnBranches_le_of_check`): any frozen content at the post's
response (`txnRespRoC`, as the registered `send` holds it) has no unknown fields at its top level (the runtime cells,
`txn.txnRespRt`) and its members' size is that of the frozen elements of the runtime cells (`respOpsFz_agree`), each
the answer of an operation of the server's run at the state it ran on (`txn.responseOpIs`): every such state is the
state of the log the transaction met with a prefix of the run's changes applied, sorted, and within the workload (the
log the transaction met within it, a prefix of the certified log after; the run's changes a revision of that log,
`txnApplied_log`). The post is given back. -/
theorem txnAppliedAns_replyLe (E : apply.AEnv GF) (γr γw : ReadNames) (F : mvcc.Log) (t : TxnModel)
    (Q : KVState → IProp GF) (resp : Loc) (r : w64) (w : KVWl) (n : Nat)
    (hfl : txn.opsFlat t.thenOps ∧ txn.opsFlat t.elseOps)
    (hn : t.thenOps.length ≤ n ∧ t.elseOps.length ≤ n) :
    ⊢ srvKVInvsOff E γr -∗ kvWlIs γr.kv (some w) -∗ v3rpc.txnAppliedAns E γw F t Q resp r ={⊤}=∗
      v3rpc.txnAppliedAns E γw F t Q resp r ∗
      □ ∀ cc : EtcdPb.TxnRespC, EtcdPb.txnRespRoC resp cc -∗ ⌜EtcdPb.txnRespSize cc ≤ kvReplyMax w n⌝ := by
  iintro #Hinvs #Hpin Hans
  ihave #Hinvs0 := Hinvs
  iunfold srvKVInvsOff at Hinvs0
  icases Hinvs0 with ⟨-, -, -, -, %Hew, -⟩
  have : ∀ l, Persistent (E.Nx l) := Hew.2.1.1
  iunfold v3rpc.txnAppliedAns at Hans
  icases Hans with ⟨%tw, %hm, %rq', %t', %x, %x', %l, %skip, %Hst, Hout, #Hrt, #Hcert, Htok, #Hwit, #Hcok, #Hrcpt,
    %Hwf, HQv⟩
  iunfold apply.txnOutcomeIs at Hout
  icases Hout with ⟨#Hres, Hns⟩
  imod srvKVInvs_logIn E γr w x'.log $$ Hinvs Hpin Hcok with %Hin'
  imodintro
  isplitl [Hns Htok HQv]
  · iunfold v3rpc.txnAppliedAns
    iexists tw, hm, rq', t', x, x', l, skip
    isplitl []; · ipureintro; exact Hst
    isplitl [Hns]
    · simp only [apply.txnOutcomeIs]
      isplitl []
      · iexact Hres
      · iexact Hns
    iframe Htok HQv Hrt Hcert Hwit Hcok Hrcpt
    ipureintro; exact Hwf
  obtain ⟨-, hw, ht, htt, hstep, -, -, -, -, hsk⟩ := Hst
  subst htt hsk
  have hlog := txnApplied_log tw t' hm rq' x x' l false hw ht hstep
  have Hin := Hin'.prefix (applyStep_prefix _ _ x x' _ hstep)
  generalize hs : mvcc.stateAfter x.log = s at *
  generalize hrv : (W64 (x.log.length : Int) : w64) = rv at *
  -- the run's changes are within the workload, and so is every state of the run
  have hch : mvcc.ChIn w.keys w.valMax (txn.srvRunTxn rv s t').2.1 := by
    by_cases h0 : (txn.srvRunTxn rv s t').2.1 = []
    · rw [h0]; intro k v l hm; cases hm
    · apply Hin'
      rw [hlog]; unfold mvcc.commitLog; simp [h0]
  have hsS : s.Pairwise etcdKvLess := by rw [← hs]; exact mvcc.stateAfter_sorted _
  have hsI : ∀ v ∈ s, mvcc.KvIn w.keys w.valMax v := by rw [← hs]; exact mvcc.stateAfter_in Hin
  simp only [txn.srvRunTxn] at hch ⊢
  have hst : ∀ i, (mvcc.applyChanges rv s (txn.srvOps s rv s ((t'.branch (txn.txnOk s t')).take i)).1).Pairwise etcdKvLess ∧
      ∀ v ∈ mvcc.applyChanges rv s (txn.srvOps s rv s ((t'.branch (txn.txnOk s t')).take i)).1, mvcc.KvIn w.keys w.valMax v := by
    intro i
    have happ := txn.srvOps_append s rv s ((t'.branch (txn.txnOk s t')).take i) ((t'.branch (txn.txnOk s t')).drop i)
    rw [List.take_append_drop] at happ
    have hci : mvcc.ChIn w.keys w.valMax (txn.srvOps s rv s ((t'.branch (txn.txnOk s t')).take i)).1 := by
      intro k v l hm
      apply hch k v l
      rw [happ]; exact List.mem_append_left _ hm
    exact ⟨mvcc.applyChanges_sorted rv _ hsS, mvcc.applyChanges_in rv _ hci s hsI⟩
  have hflo : txn.opsFlat (t'.branch (txn.txnOk s t')) := by
    unfold TxnModel.branch; split
    · exact hfl.1
    · exact hfl.2
  have hlen : (t'.branch (txn.txnOk s t')).length ≤ n := by
    unfold TxnModel.branch; split
    · exact hn.1
    · exact hn.2
  simp only [EtcdPb.txnRespRoC_eq]
  iintro !> %cc #Hc
  iunfold txn.txnResponseIs at Hres
  icases Hres with ⟨-, Hf⟩
  iunfold txn.txnRespFieldsIs at Hf
  icases Hf with ⟨%h, -, -, -, -, Hrs⟩
  iunfold txn.respsIs at Hrs
  icases Hrs with ⟨%sl, %ps, #Hsl, #Hps, #Hops⟩
  iunfold txn.txnRespRt at Hrt
  icases Hrt with ⟨#Hpb0, %h0, #HH0, #Hpbh, #Hrst⟩
  iunfold txn.respsRt at Hrst
  icases Hrst with ⟨%sl', %ps', %cs, #Hsl', #Hps', #Hcs, %Hcu⟩
  ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ Hsl Hsl'
  subst e1
  ihave %e2 := ownSlice_agree _ _ _ _ _ $$ Hps Hps'
  subst e2
  icases Hc with ⟨-, Hs', #Hpb, -⟩
  iunfold EtcdPb.txnRespSubs at Hs'
  icases Hs' with ⟨%ph, %s3, %ps3, #HH3, #Hoh, -, #HS3, #HL3, #Hcs3⟩
  ihave %e3 := typedPointsto_agree_wand _ _ _ _ _ $$ HH3 HH0
  subst e3
  ihave %e4 := typedPointsto_agree_wand _ _ _ _ _ $$ HS3 Hsl
  subst e4
  ihave %e5 := ownSlice_agree _ _ _ _ _ $$ HL3 Hps
  subst e5
  ihave %hu := pbMsg_uf_agree _ resp _ _ $$ Hpb Hpb0
  ihave %hh := optHdr_uf_nil ph cc.header $$ Hpbh Hoh
  ihave #Fz1 := EtcdPb.respOpsRoC_fz ps3 cc.responses $$ Hcs3
  ihave #Fz2 := EtcdPb.respOpsRoC_fz ps3 cs $$ Hcs
  ihave %hsz := EtcdPb.respOpsFz_agree ps3 cc.responses cs $$ Fz1 Fz2
  ihave %hfl' := respOpsRoC_flat w s rv _ s ps3 cs hflo hst $$ Hops Hcs
  ipureintro
  have h1 := EtcdPb.optHdrSize_le cc.header hh
  have h2 := EtcdPb.txnBoolSize_le cc.succeeded
  have h3 := EtcdPb.respOpsSize_le_flat cs (hfl'.2 Hcu)
  have h4 : cs.length ≤ n := by rw [hfl'.1]; exact hlen
  have h5 := Nat.mul_le_mul_right (EtcdPb.msgLen (EtcdPb.respOpFlatMax w.keyMax w.valMax w.keys.length)) h4
  have h6 := kvReplyMax_txn w n
  rw [EtcdPb.txnRespSize_eq, hu, List.length_nil, hsz]
  unfold EtcdPb.hdrOptSize
  omega

end lemmas

end EtcdGrove
end Perennial
