/-
**The KV handlers' reply bounds at a workload** (#81, the FIT route's step 3a, 2026-12-06; design
`grpc/s12f/FIT-A-DESIGN.md` §1, §3, §4.1; step 2's pin `kvWlIs`, `grpc/s13f/FIT-A2-TEXTS.md` §4). Lean-first (no
Rocq counterpart). Proof-internal: no trust, no spec, no statement of an existing spec changes.

**The largest reply** (`kvReplyMax w`): at a cluster whose KV workload is `w` (the pin `kvWlIs γk (some w)`), the
largest of a Range, a Put, a DeleteRange, a Compaction and a flat Txn of at most `v3rpc.maxTxnOpsCap` operations
(the server's scope restriction `v3rpc.maxTxnOpsOk`, `maxTxnOpsOk_iff`), each at most `w.keys.length` key-values of
at most `EtcdPb.kvRecMax w.keyMax w.valMax` bytes. The content-level bounds (`putResp_le_kvReplyMax`, ...) are step
1's (`ReplySize.lean`) at the workload's key and value bounds.

**The certified log is within the workload** (`kvInv_inA`, beside `kvInv_keysA`): the KV invariant's `kvWork` keeps
every committed entry within the pinned workload (`kvWlOk`), so the KV model of every committed raft prefix is within
it (`kvModel_in`); with auth off the store's witness `E.Nx` is that model's (`srvKVInvs`' tie), so every log a handler
post certifies is within it (`srvKVInvs_logIn`).

**The handler-level bounds**, over S6R's posts (their runtime cells, D12kv): a frozen reply at the post's response
(any content `c` with the reply type's `…RoC resp c`, as the registered `send` holds it) is at most `kvReplyMax w`:
`putApplied_replyLe` (Put), `deleteApplied_replyLe` (DeleteRange), `compactResp_replyLe` (Compaction, from
`compactOut`'s cells; at most `hdrRecMax`, any workload). The contents' unknown fields are read off the runtime
cells (`pbMsg … []`) by agreement (`pbMsg_uf_agree`).

**Not here (stopped, step 3a's report)**: Range (`rangeAnsOkM`) and Txn (`txnReadAnsM`, `txnAppliedAns`). Their
runtime cells (`txn.rangeRespRt`, `txn.respsRt`) freeze the key-values (resp. the `ResponseOp`s) at some contents
whose unknown fields they leave at `ufWire` only, so no bound follows from the posts; the content-level bounds
(`rangeResp_le_kvReplyMax`, `txnResp_le_kvReplyMax`) are here for when they pin them.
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
of at most 4999), as a named constant for the reply bound (`kvReplyMax`). -/
@[word_unfold] def maxTxnOpsCap : Nat := 4999

/-- The scope restriction, over the named constant (`maxTxnOpsOk`'s own text unchanged). -/
theorem maxTxnOpsOk_iff (n : Int) : maxTxnOpsOk n ↔ n ≤ (maxTxnOpsCap : Int) := by
  unfold maxTxnOpsOk maxTxnOpsCap
  constructor <;> intro h <;> omega

end v3rpc

/-! ## The largest reply -/

/-- **The largest KV reply** (FIT (A), #81) a member of a cluster with the workload `w` sends, at a transaction
budget of at most `v3rpc.maxTxnOpsCap`: the largest of Range, DeleteRange, Put, and a flat Txn of that many
operations, each at most `w.keys.length` key-values of `EtcdPb.kvRecMax w.keyMax w.valMax` bytes (a Compaction's,
a header, is below each). -/
def kvReplyMax (w : KVWl) : Nat :=
  max (max (EtcdPb.hdrRecMax + w.keys.length * EtcdPb.kvRecMax w.keyMax w.valMax + 13)
        (EtcdPb.hdrRecMax + 11 + w.keys.length * EtcdPb.kvRecMax w.keyMax w.valMax))
      (max (EtcdPb.hdrRecMax + EtcdPb.kvRecMax w.keyMax w.valMax)
        (EtcdPb.hdrRecMax + 2 + v3rpc.maxTxnOpsCap *
          EtcdPb.msgLen (EtcdPb.respOpFlatMax w.keyMax w.valMax w.keys.length)))

theorem kvReplyMax_range (w : KVWl) :
    EtcdPb.hdrRecMax + w.keys.length * EtcdPb.kvRecMax w.keyMax w.valMax + 13 ≤ kvReplyMax w :=
  Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)

theorem kvReplyMax_del (w : KVWl) :
    EtcdPb.hdrRecMax + 11 + w.keys.length * EtcdPb.kvRecMax w.keyMax w.valMax ≤ kvReplyMax w :=
  Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)

theorem kvReplyMax_put (w : KVWl) : EtcdPb.hdrRecMax + EtcdPb.kvRecMax w.keyMax w.valMax ≤ kvReplyMax w :=
  Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)

theorem kvReplyMax_txn (w : KVWl) :
    EtcdPb.hdrRecMax + 2 + v3rpc.maxTxnOpsCap *
      EtcdPb.msgLen (EtcdPb.respOpFlatMax w.keyMax w.valMax w.keys.length) ≤ kvReplyMax w :=
  Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)

theorem kvReplyMax_hdr (w : KVWl) : EtcdPb.hdrRecMax ≤ kvReplyMax w :=
  Nat.le_trans (Nat.le_add_right _ _) (kvReplyMax_put w)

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

theorem putResp_le_kvReplyMax (w : KVWl) (c : EtcdPb.PutRespC) (hu : EtcdPb.putRespUfNil c)
    (hk : ∀ k, c.prevKv = some k → EtcdPb.kvIn w.keyMax w.valMax k) : EtcdPb.putRespSize c ≤ kvReplyMax w :=
  Nat.le_trans (EtcdPb.putRespSize_le c hu hk) (kvReplyMax_put w)

theorem delRangeResp_le_kvReplyMax (w : KVWl) (c : EtcdPb.DelRangeRespC) (hu : EtcdPb.delRangeRespUfNil c)
    (hk : ∀ k ∈ c.prevKvs, EtcdPb.kvIn w.keyMax w.valMax k) (hn : c.prevKvs.length ≤ w.keys.length) :
    EtcdPb.delRangeRespSize c ≤ kvReplyMax w := by
  have h1 := EtcdPb.delRangeRespSize_le c hu hk
  have h2 := Nat.mul_le_mul_right (EtcdPb.kvRecMax w.keyMax w.valMax) hn
  have h3 := kvReplyMax_del w
  omega

theorem rangeResp_le_kvReplyMax (w : KVWl) (c : EtcdPb.RangeRespC) (hu : EtcdPb.rangeRespUfNil c)
    (hk : ∀ k ∈ c.kvs, EtcdPb.kvIn w.keyMax w.valMax k) (hn : c.kvs.length ≤ w.keys.length) :
    EtcdPb.rangeRespSize c ≤ kvReplyMax w := by
  have h1 := EtcdPb.rangeRespSize_le c hu hk
  have h2 := Nat.mul_le_mul_right (EtcdPb.kvRecMax w.keyMax w.valMax) hn
  have h3 := kvReplyMax_range w
  omega

theorem compactResp_le_kvReplyMax (w : KVWl) (c : EtcdPb.CompactRespC) (hu : EtcdPb.compactRespUfNil c) :
    EtcdPb.compactRespSize c ≤ kvReplyMax w :=
  Nat.le_trans (EtcdPb.compactRespSize_le c hu) (kvReplyMax_hdr w)

theorem txnResp_le_kvReplyMax (w : KVWl) (t : EtcdPb.TxnRespC)
    (h : EtcdPb.txnRespFlatIn w.keyMax w.valMax w.keys.length t)
    (hn : t.responses.length ≤ v3rpc.maxTxnOpsCap) : EtcdPb.txnRespSize t ≤ kvReplyMax w := by
  have h1 := EtcdPb.txnRespSize_le_flat t h
  have h2 := Nat.mul_le_mul_right (EtcdPb.msgLen (EtcdPb.respOpFlatMax w.keyMax w.valMax w.keys.length)) hn
  have h3 := kvReplyMax_txn w
  omega

/-- **A state's key-value found by key, within the workload**. -/
theorem findKey_in {ks : List GoString} {vm : Nat} (k : GoString) {s : List EtcdKv}
    (hs : ∀ v ∈ s, mvcc.KvIn ks vm v) : ∀ v, mvcc.findKey k s = some v → mvcc.KvIn ks vm v :=
  fun v h => hs v (List.mem_of_find?_eq_some h)

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-! ## The certified log within the workload -/

/-- **A committed raft prefix's model is within the pinned workload** (`kvInv_keysA`'s counterpart): the KV
invariant's work log within it (`kvWork`'s `kvWlOk` at the pin), the prefix's model a prefix's of it. -/
theorem kvInv_inA (γr : ReadNames) (A : List EntryModel) (w : KVWl) :
    ⊢ kvInv (GF := GF) γr.raft γr.kv -∗ srvRaftLogInv γr.raft -∗ kvWlIs γr.kv (some w) -∗
      srvRLogLb γr.raft A ={⊤}=∗ ⌜mvcc.LogIn w.keys w.valMax (kvModel γr.kv A)⌝ := by
  iintro #HkI #HrI #Hpin #HA
  iunfold kvInv at HkI
  icases HkI with ⟨#HkI, #HkISh⟩
  have HkvM := kvMainN_sub
  iinv HkI with >Hi Hclose
  icases Hi with ⟨%Lf, HLf, Hσ', %Hok', #Hw, HG⟩
  ihave #Hw2 := Hw
  iunfold kvWork at Hw2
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
`srvKVInvs`' tie `E.Nx = kvNxOff`). -/
theorem srvKVInvs_logIn (E : apply.AEnv GF) (γr : ReadNames) (w : KVWl) (l : mvcc.Log) :
    ⊢ srvKVInvs E γr -∗ kvWlIs γr.kv (some w) -∗ E.Nx l ={⊤}=∗ ⌜mvcc.LogIn w.keys w.valMax l⌝ := by
  iintro #Hinvs #Hpin Hnx
  iunfold srvKVInvs at Hinvs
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

/-- **A successful `Put`'s reply is at most `kvReplyMax w`** (auth off, the pin at `some w`): any frozen content at
the post's response (`putRespRoC`, as the registered `send` holds it) has no unknown fields (the runtime cells,
`txn.putRespRt`) and its previous key-value the state's (within the workload: the log the put met is a prefix of
the certified log after, `applyStep_prefix`). The post is given back. -/
theorem putApplied_replyLe (E : apply.AEnv GF) (γr γw : ReadNames) (F : mvcc.Log) (o : OpFull)
    (Q : KVState → IProp GF) (resp : Loc) (r : w64) (w : KVWl) :
    ⊢ srvKVInvs E γr -∗ kvWlIs γr.kv (some w) -∗ v3rpc.putApplied E γw F o Q resp r ={⊤}=∗
      v3rpc.putApplied E γw F o Q resp r ∗
      □ ∀ c : EtcdPb.PutRespC, EtcdPb.putRespRoC resp c -∗ ⌜EtcdPb.putRespSize c ≤ kvReplyMax w⌝ := by
  iintro #Hinvs #Hpin Hap
  ihave #Hinvs0 := Hinvs
  iunfold srvKVInvs at Hinvs0
  icases Hinvs0 with ⟨-, -, -, -, %Hew, -⟩
  have : ∀ l, Persistent (E.Nx l) := Hew.2.2.1.1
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
  apply putResp_le_kvReplyMax w c ⟨hu, hh⟩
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

/-- **A successful `DeleteRange`'s reply is at most `kvReplyMax w`** (as `putApplied_replyLe`): its previous
key-values the deleted range of the state (a sublist of it: at most `w.keys.length`, each within the workload). -/
theorem deleteApplied_replyLe (E : apply.AEnv GF) (γr γw : ReadNames) (F : mvcc.Log) (o : OpFull)
    (Q : KVState → IProp GF) (resp : Loc) (r : w64) (w : KVWl) :
    ⊢ srvKVInvs E γr -∗ kvWlIs γr.kv (some w) -∗ v3rpc.deleteApplied E γw F o Q resp r ={⊤}=∗
      v3rpc.deleteApplied E γw F o Q resp r ∗
      □ ∀ c : EtcdPb.DelRangeRespC, EtcdPb.delRangeRespRoC resp c -∗
        ⌜EtcdPb.delRangeRespSize c ≤ kvReplyMax w⌝ := by
  iintro #Hinvs #Hpin Hap
  ihave #Hinvs0 := Hinvs
  iunfold srvKVInvs at Hinvs0
  icases Hinvs0 with ⟨-, -, -, -, %Hew, -⟩
  have : ∀ l, Persistent (E.Nx l) := Hew.2.2.1.1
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
  apply delRangeResp_le_kvReplyMax w c ⟨hu, hh⟩
  · intro k hkm
    rw [hk] at hkm
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hkm
    exact kvIn_kvCOf w v (Hs v (hsub.subset hv))
  · rw [hk, List.length_map]
    exact Nat.le_trans hsub.length_le Hlen

/-- **A successful `Compact`'s reply is at most `kvReplyMax w`** (at most a header's record, any workload): from
`compactOut`'s runtime cells (both levels' hidden cells with no unknown fields), any frozen content at the response
has none. -/
theorem compactResp_replyLe (resp h : Loc) (w : KVWl) :
    ⊢ pbMsg (GF := GF) etcdserverpb.CompactionResponse resp [] -∗
      structFieldRef etcdserverpb.CompactionResponse go!"Header" resp ↦□ h -∗
      pbMsg etcdserverpb.ResponseHeader h [] -∗
      □ ∀ c : EtcdPb.CompactRespC, EtcdPb.compactRespRoC resp c -∗
        ⌜EtcdPb.compactRespSize c ≤ kvReplyMax w⌝ := by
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
  exact compactResp_le_kvReplyMax w c ⟨hu, hh⟩

end lemmas

end EtcdGrove
end Perennial
