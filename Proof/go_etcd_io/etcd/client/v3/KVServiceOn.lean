/-
**etcd's specs of the KV service with auth on** (the auth plan's E3zb, 2026-10-28;
`KVService.lean`'s, for a member started with auth on): metadata-indexed gRPC specs
(`GrpcSpecMd`), whose replies carry what the server's answers with auth on add
(`v3rpc.srvKVAnsOn`) at the token of the metadata the handler sees (`auth.mdTokenOf`, what
`AuthInfoFromCtx` reads of its context, `auth.ctxToken`):
- a write (`Put`, `DeleteRange`, a writing `Txn`): its grant (`v3rpc.writeGrantOn`: the request with
  the header the server stamped was granted at the committed log before its entry, the header's user
  the empty one or the one the token was issued to, and the entry committed);
- a read (`Range`, a read-only `Txn`), at a lower bound `n` of the auth store's published index the
  caller gives (`auth.authPubLbM`; `0` is free): its check's class (`v3rpc.rangeAuthed`,
  `v3rpc.txnAuthed`: the permissions it saw granted at states recorded at an index at least `n`,
  for an auth info that is the caller's).
Every request Go accepts (N1b-1: until then only those of the shape the permission cache decided,
`auth.reqShape`, `kvShapeAll`). Otherwise as auth off: the replies are
`putReplied`, `rangeReplyOk`, `deleteReplied`, `txnReplied` (the mode-`on` model's state is the
state of the log read, `kvStM true`). Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.KVService
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.ServerKVOn

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

namespace client

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3 go_etcd_io.etcd.server.v3.etcdserver

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

end defs

section defsHF
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF] [GoLocalContext]
variable [sem : go.Semantics]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
attribute [local instance] GooseGlobalGS.gooseInvGS

/-- **etcd's `Put` with auth on**: `etcdPutSpec`'s, the caller's update told the put's grant at
the token of the attempt's metadata when it fires (`v3rpc.kvOpAuOn`, 5a), the reply also with the
grant. A put's lease `0`, or any lease at the revocable lease mode (the server's `putPermitOn`,
auth-lease S3b; a missing lease is the server's `ErrLeaseNotFound`, an error). (DRAFT, k8s etcd3 7c-1b, HS-4: the caller's error outcome at every description, `□ ∀ d, Ψe d`: no information on an error) -/
def etcdPutSpecOnW (T : IProp GF) (E : apply.AEnv GF) (ρ : ReqNames) (cid mid : w64) :
    GrpcMd → OpFull → (PutRespM → IProp GF) → (GoString → IProp GF) → IProp GF :=
  fun md (o : OpFull) (Φ : PutRespM → IProp GF) (Ψe : GoString → IProp GF) =>
    iprop((□ ∀ d, Ψe d) ∗ ∃ F : mvcc.Log, srvApi.kvLogLb E.γs F ∗
      ∃ Q : KVState → IProp GF, ⌜o.leaseID = W64 0 ∨ ρ.kv.lm = .revocable⌝ ∗
        v3rpc.kvOpAuOn T E ρ (auth.mdTokenOf md) (.put o) Q ∗
        ∀ m : PutRespM, putReplied E ρ.rd F o Q cid mid m -∗
          v3rpc.writeGrantOn T E ρ (auth.mdTokenOf md) (irrPut o) -∗ Φ m)

/-- **etcd's `Put` with auth on, a refusal with its reason** (error reasons, 2026-12-22): `etcdPutSpecOnW`, the
error outcome told, at lease `0`, what the description says of the request (`v3rpc.putRefusedD`: why the auth store
denied it, or that auth is on), at a prefix of the requested log past `L₁`, a lower bound the caller has (`[]`: none). -/
def etcdPutSpecOnWhyW (T : IProp GF) (E : apply.AEnv GF) (ρ : ReqNames) (cid mid : w64) :
    GrpcMd → OpFull → (PutRespM → IProp GF) → (GoString → IProp GF) → IProp GF :=
  fun md (o : OpFull) (Φ : PutRespM → IProp GF) (Ψe : GoString → IProp GF) =>
    iprop(∃ L₁ : List EntryModel, (⌜L₁ = []⌝ ∨ srvReqLogLb ρ.raft L₁) ∗
      (□ ∀ d, (⌜o.leaseID = W64 0⌝ → v3rpc.putRefusedD T E.authMode ρ (auth.mdTokenOf md) o L₁ d) -∗ Ψe d) ∗
      ∃ F : mvcc.Log, srvApi.kvLogLb E.γs F ∗
      ∃ Q : KVState → IProp GF, ⌜o.leaseID = W64 0 ∨ ρ.kv.lm = .revocable⌝ ∗
        v3rpc.kvOpAuOn T E ρ (auth.mdTokenOf md) (.put o) Q ∗
        ∀ m : PutRespM, putReplied E ρ.rd F o Q cid mid m -∗
          v3rpc.writeGrantOn T E ρ (auth.mdTokenOf md) (irrPut o) -∗ Φ m)

/-- A caller that ignores the error meets the entry with the reason. -/
theorem etcdPutSpecOnWhyW_of (T : IProp GF) (E : apply.AEnv GF) (ρ : ReqNames) (cid mid : w64) :
    ∀ md o Φ Ψe, etcdPutSpecOnW (GF := GF) T E ρ cid mid md o Φ Ψe ⊢ etcdPutSpecOnWhyW T E ρ cid mid md o Φ Ψe := by
  intro md o Φ Ψe
  unfold etcdPutSpecOnW etcdPutSpecOnWhyW
  iintro ⟨#HΨe, H⟩
  iexists []
  iframe H
  isplitr
  · ileft; ipureintro; rfl
  iintro !> %d -
  iapply HΨe

end defsHF

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]


/-- **`etcdPutSpecOnW` at the messages' models** (S2, heap-free vocabulary, 2026-11-23: the spec is
`etcdPutSpecOnW`, over the models alone, what a service table holds; this is its form at the message
types). -/
def etcdPutSpecOn (T : IProp GF) (E : apply.AEnv GF) (ρ : ReqNames) (cid mid : w64) :
    GrpcSpecMd (GF := GF) pbPutRequestU pbPutResponse :=
  etcdPutSpecOnW T E ρ cid mid

/-- `etcdPutSpecOnWhyW` at the messages' models. -/
def etcdPutSpecOnWhy (T : IProp GF) (E : apply.AEnv GF) (ρ : ReqNames) (cid mid : w64) :
    GrpcSpecMd (GF := GF) pbPutRequestU pbPutResponse :=
  etcdPutSpecOnWhyW T E ρ cid mid

end defs

section defsHF
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF] [GoLocalContext]
variable [sem : go.Semantics]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
attribute [local instance] GooseGlobalGS.gooseInvGS

/-- **etcd's `DeleteRange` with auth on**: `etcdDeleteSpec`'s, the caller's update told the delete's grant (`v3rpc.kvOpAuOn`),
the reply also with the grant. (DRAFT, k8s etcd3 7c-1b, HS-4: the caller's error outcome at every description, `□ ∀ d, Ψe d`: no information on an error) -/
def etcdDeleteSpecOnW (T : IProp GF) (E : apply.AEnv GF) (ρ : ReqNames) (cid mid : w64) :
    GrpcMd → OpFull → (DelRespM → IProp GF) → (GoString → IProp GF) → IProp GF :=
  fun md (o : OpFull) (Φ : DelRespM → IProp GF) (Ψe : GoString → IProp GF) =>
    iprop((□ ∀ d, Ψe d) ∗ ∃ F : mvcc.Log, srvApi.kvLogLb E.γs F ∗
      ∃ Q : KVState → IProp GF,
        v3rpc.kvOpAuOn T E ρ (auth.mdTokenOf md) (.deleteRange o) Q ∗
        ∀ m : DelRespM, deleteReplied E ρ.rd F o Q cid mid m -∗
          v3rpc.writeGrantOn T E ρ (auth.mdTokenOf md) (irrDeleteRange o) -∗ Φ m)

end defsHF

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]


/-- **`etcdDeleteSpecOnW` at the messages' models** (S2, heap-free vocabulary, 2026-11-23: the spec
is `etcdDeleteSpecOnW`, over the models alone, what a service table holds; this is its form at the
message types). -/
def etcdDeleteSpecOn (T : IProp GF) (E : apply.AEnv GF) (ρ : ReqNames) (cid mid : w64) :
    GrpcSpecMd (GF := GF) pbDeleteRangeRequestU pbDeleteRangeResponse :=
  etcdDeleteSpecOnW T E ρ cid mid

end defs

section defsHF
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF] [GoLocalContext]
variable [sem : go.Semantics]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
attribute [local instance] GooseGlobalGS.gooseInvGS

/-- **etcd's `Range` with auth on**: `etcdRangeSpec`'s, with a lower bound `n` of the published
auth index, the reply also with the read's check (`rangeAuthed`). (DRAFT, k8s etcd3 7c-2 part 2,
S6: the caller's error outcome at every description, `□ ∀ d, Ψe d`: no information on an error) -/
def etcdRangeSpecOnW (T : IProp GF) (E : apply.AEnv GF) (γr : ReadNames) (cid mid : w64) :
    GrpcMd → OpFull → (RangeRespM → IProp GF) → (GoString → IProp GF) → IProp GF :=
  fun md (o : OpFull) (Φ : RangeRespM → IProp GF) (Ψe : GoString → IProp GF) =>
    iprop((□ ∀ d, Ψe d) ∗ ∃ (c : w64) (F : mvcc.Log) (Q : KVState → IProp GF) (n : Nat), committedAtLeast γr c ∗
      srvApi.kvLogLb E.γs F ∗ auth.authPubLbM E.authMode n ∗
      (⌜Q = fun _ => iprop(True)⌝ ∨ (⌜o.base.serializable = false⌝ ∗ kvReadAu γr.kv Q)) ∗
      ∀ m : RangeRespM, rangeReplyOk E γr c F o cid mid Q m -∗
        v3rpc.rangeAuthed T E γr c n (auth.mdTokenOf md) o -∗ Φ m)

/-- **etcd's `Range` with auth on, a refusal with its reason** (error reasons, 2026-12-22): `etcdRangeSpecOnW`, the
error outcome told what the description says of the request (`v3rpc.rangeRefusedD`). -/
def etcdRangeSpecOnWhyW (T : IProp GF) (E : apply.AEnv GF) (γr : ReadNames) (cid mid : w64) :
    GrpcMd → OpFull → (RangeRespM → IProp GF) → (GoString → IProp GF) → IProp GF :=
  fun md (o : OpFull) (Φ : RangeRespM → IProp GF) (Ψe : GoString → IProp GF) =>
    iprop(∃ (c : w64) (F : mvcc.Log) (Q : KVState → IProp GF) (n : Nat), committedAtLeast γr c ∗
      srvApi.kvLogLb E.γs F ∗ auth.authPubLbM E.authMode n ∗
      (□ ∀ d, v3rpc.rangeRefusedD T E.authMode γr c n (auth.mdTokenOf md) o d -∗ Ψe d) ∗
      (⌜Q = fun _ => iprop(True)⌝ ∨ (⌜o.base.serializable = false⌝ ∗ kvReadAu γr.kv Q)) ∗
      ∀ m : RangeRespM, rangeReplyOk E γr c F o cid mid Q m -∗
        v3rpc.rangeAuthed T E γr c n (auth.mdTokenOf md) o -∗ Φ m)

/-- A caller that ignores the error meets the entry with the reason. -/
theorem etcdRangeSpecOnWhyW_of (T : IProp GF) (E : apply.AEnv GF) (γr : ReadNames) (cid mid : w64) :
    ∀ md o Φ Ψe, etcdRangeSpecOnW (GF := GF) T E γr cid mid md o Φ Ψe ⊢
      etcdRangeSpecOnWhyW T E γr cid mid md o Φ Ψe := by
  intro md o Φ Ψe
  unfold etcdRangeSpecOnW etcdRangeSpecOnWhyW
  iintro ⟨#HΨe, %c, %F, %Q, %n, Hc, HF, Hn, Hq, Hk⟩
  iexists c, F, Q, n
  iframe Hc HF Hn Hq Hk
  iintro !> %d -
  iapply HΨe

end defsHF

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]


/-- **`etcdRangeSpecOnW` at the messages' models** (S2, heap-free vocabulary, 2026-11-23: the spec
is `etcdRangeSpecOnW`, over the models alone, what a service table holds; this is its form at the
message types). -/
def etcdRangeSpecOn (T : IProp GF) (E : apply.AEnv GF) (γr : ReadNames) (cid mid : w64) :
    GrpcSpecMd (GF := GF) pbRangeRequest pbRangeResponse :=
  etcdRangeSpecOnW T E γr cid mid

/-- `etcdRangeSpecOnWhyW` at the messages' models. -/
def etcdRangeSpecOnWhy (T : IProp GF) (E : apply.AEnv GF) (γr : ReadNames) (cid mid : w64) :
    GrpcSpecMd (GF := GF) pbRangeRequest pbRangeResponse :=
  etcdRangeSpecOnWhyW T E γr cid mid

-- (kvscw P4, #84) The nested transactions' shape (`opPutKeys`, ..., `txnNestOk`) moved to
-- `TxnRefusal.lean`, the view spec's vocabulary.


-- (kvscw T3, #84) `txnNestOk_of_plain` moved to `KVService.lean` (the members' `etcdTxnSpec_E`).

theorem opDelOps_nil_of_mem : ∀ (us : List TxnOp), opsDelOps us = [] → ∀ v ∈ us, opDelOps v = []
  | [], _, v, hv => by cases hv
  | u :: us, h, v, hv => by
    simp only [opsDelOps, List.append_eq_nil_iff] at h
    rcases List.mem_cons.mp hv with rfl | hv
    · exact h.1
    · exact opDelOps_nil_of_mem us h.2 v hv

mutual
theorem txnSibSafe_noDel_aux : ∀ op : TxnOp, opDelOps op = [] → txnSibSafe op
  | .txn _ ts es, h => by
    simp only [opDelOps, List.append_eq_nil_iff] at h
    exact ⟨txnSibSafeL_noDel_aux ts h.1, txnSibSafeL_noDel_aux es h.2⟩
  | .get _, _ => trivial
  | .put _ _ _, _ => trivial
  | .delete _, _ => trivial
  | .putKeep _ _, _ => trivial
  | .putIgnVal _ _, _ => trivial

theorem txnSibSafeL_noDel_aux : ∀ ops : List TxnOp, opsDelOps ops = [] → txnSibSafeL ops
  | [], _ => trivial
  | u :: us, h => by
    simp only [opsDelOps, List.append_eq_nil_iff] at h
    refine ⟨fun v hv => ?_, txnSibSafe_noDel_aux u h.1, txnSibSafeL_noDel_aux us h.2⟩
    have hv' := opDelOps_nil_of_mem us h.2 v hv
    cases u with
    | txn _ _ _ => intro k _ o ho; rw [hv'] at ho; cases ho
    | _ => trivial
end

/-- **Operations with no delete at any depth are sibling-safe** (L8). -/
theorem txnSibSafeL_of_noDel (ops : List TxnOp) (h : opsDelOps ops = []) : txnSibSafeL ops := by
  exact txnSibSafeL_noDel_aux ops h

end defs

section defsHF
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF] [GoLocalContext]
variable [sem : go.Semantics]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
attribute [local instance] GooseGlobalGS.gooseInvGS

/-- **A transaction's auth facts, as its reply carries them** (persistent): a read-only one's
check (`txnAuthed`), a writing one's grant. -/
def txnAuthOn (T : IProp GF) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (c : w64) (n : Nat)
    (tok : Option GoString) (t : TxnModel) : IProp GF :=
  if txn.txnReadonly t then v3rpc.txnAuthed T E γr c n tok t
  else iprop(∃ tw : txn.TxnModelW, ⌜tw.toModel = t⌝ ∗ v3rpc.writeGrantOn T E ρ tok (irrTxn tw))

instance txnAuthOn_persistent (T : IProp GF) [Persistent T] (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames)
    (c : w64) (n : Nat) (tok : Option GoString) (t : TxnModel) :
    Persistent (txnAuthOn (GF := GF) T E ρ γr c n tok t) := by
  unfold txnAuthOn; split <;> infer_instance

end defsHF

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]


/-- A writing transaction's auth facts are its grant (L13). -/
theorem txnAuthOn_write (T : IProp GF) [Persistent T] (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (c : w64)
    (n : Nat) (tok : Option GoString) (t : TxnModel) (h : txn.txnReadonly t = false) :
    txnAuthOn (GF := GF) T E ρ γr c n tok t ⊣⊢
      ∃ tw : txn.TxnModelW, ⌜tw.toModel = t⌝ ∗ v3rpc.writeGrantOn T E ρ tok (irrTxn tw) := by
  unfold txnAuthOn
  rw [h]
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact .rfl

theorem opsPutKeys_append : ∀ (a b : List TxnOp), opsPutKeys (a ++ b) = opsPutKeys a ++ opsPutKeys b
  | [], b => by simp [opsPutKeys]
  | x :: a, b => by simp [opsPutKeys, opsPutKeys_append a b, List.append_assoc]

theorem mem_opsPutKeys_of_mem : ∀ (ops : List TxnOp) (op : TxnOp), op ∈ ops →
    ∀ k ∈ opPutKeys op, k ∈ opsPutKeys ops
  | [], _, h, _, _ => by cases h
  | x :: ops, op, h, k, hk => by
    simp only [opsPutKeys, List.mem_append]
    rcases List.mem_cons.mp h with rfl | h
    · exact Or.inl hk
    · exact Or.inr (mem_opsPutKeys_of_mem ops op h k hk)

mutual
theorem opPerms_put : ∀ (w : txn.TxnOpW) (k : GoString), k ∈ opPutKeys w.toOp →
    ((k, [], .write) : apply.Perm3) ∈ opPerms w
  | .get _, k, h => by simp [txn.TxnOpW.toOp, opPutKeys] at h
  | .put o, k, h => by
    have hk : k = o.key := by
      simp only [txn.TxnOpW.toOp, txn.putTxnOp] at h
      by_cases h1 : o.ignoreValue = true <;> by_cases h2 : o.ignoreLease = true <;>
        simp_all [opPutKeys]
    subst hk; simp [opPerms, apply.putPerms]
  | .delete _, k, h => by simp [txn.TxnOpW.toOp, opPutKeys] at h
  | .txn cs ts es, k, h => by
    simp only [txn.TxnOpW.toOp, opPutKeys, List.mem_append] at h
    simp only [opPerms, List.mem_append]
    rcases h with h | h
    · exact Or.inl (Or.inr (opsPerms_put ts k h))
    · exact Or.inr (opsPerms_put es k h)

theorem opsPerms_put : ∀ (ws : List txn.TxnOpW) (k : GoString),
    k ∈ opsPutKeys (txn.TxnOpW.toOps ws) → ((k, [], .write) : apply.Perm3) ∈ opsPerms ws
  | [], k, h => by simp [txn.TxnOpW.toOps, opsPutKeys] at h
  | w :: ws, k, h => by
    simp only [txn.TxnOpW.toOps, opsPutKeys, List.mem_append] at h
    simp only [opsPerms, List.mem_append]
    rcases h with h | h
    · exact Or.inl (opPerms_put w k h)
    · exact Or.inr (opsPerms_put ws k h)
end

/-- **A put at any depth of a transaction needs the write permission on its key** (L10). -/
theorem reqPerms_irrTxn_put (tw : txn.TxnModelW) (k : GoString)
    (h : k ∈ opsPutKeys (tw.toModel.thenOps ++ tw.toModel.elseOps)) :
    ((k, [], .write) : apply.Perm3) ∈ reqPerms (irrTxn tw) := by
  have hd : apply.dispatchKind (irrTxn tw) = .txn := by
    simp [apply.dispatchKind, irrTxn, apply.irrEmpty, apply.IRRModel.txn]
  unfold reqPerms
  rw [hd]
  simp only [irrTxn]
  simp only [txn.TxnModelW.toModel, opsPutKeys_append, List.mem_append] at h
  simp only [List.mem_append]
  rcases h with h | h
  · exact Or.inl (Or.inr (opsPerms_put _ k h))
  · exact Or.inr (opsPerms_put _ k h)

/-- `reqPerms_irrTxn_put` at a put one level down in the then-branch (L10). -/
theorem reqPerms_irrTxn_nestedPut (tw : txn.TxnModelW) (cs : List CmpModel) (ts es : List TxnOp)
    (k v : GoString) (l : w64) (hm : TxnOp.txn cs ts es ∈ tw.toModel.thenOps)
    (hp : TxnOp.put k v l ∈ ts) :
    ((k, [], .write) : apply.Perm3) ∈ reqPerms (irrTxn tw) := by
  apply reqPerms_irrTxn_put tw k
  rw [opsPutKeys_append, List.mem_append]
  left
  refine mem_opsPutKeys_of_mem _ _ hm k ?_
  simp only [opPutKeys, List.mem_append]
  exact Or.inl (mem_opsPutKeys_of_mem _ _ hp k (by simp [opPutKeys]))

end defs

section defsHF
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF] [GoLocalContext]
variable [sem : go.Semantics]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
attribute [local instance] GooseGlobalGS.gooseInvGS

/-- **etcd's `Txn` with auth on**: `etcdTxnSpec`'s (a writing transaction may nest transactions: plain, `txn.txnPlain`, at every
depth; `txnNestOk`), with a lower bound `n` of the published auth index, the reply
also with the transaction's auth facts (`txnAuthOn`), a writing one's update told its grant
(`v3rpc.kvOpAuOn`). (DRAFT, k8s etcd3 7c-1b, HS-4: the caller's error outcome at every description, `□ ∀ d, Ψe d`: no information on an error) -/
def etcdTxnSpecOnW (T : IProp GF) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (cid mid : w64) :
    GrpcMd → TxnModel → (TxnRespM → IProp GF) → (GoString → IProp GF) → IProp GF :=
  fun md (t : TxnModel) (Φ : TxnRespM → IProp GF) (Ψe : GoString → IProp GF) =>
    iprop((□ ∀ d, Ψe d) ∗ ⌜txn.txnReadonly t = true → txnModelIn t⌝ ∗
      ∃ Q : KVState → IProp GF,
      (⌜txn.txnReadonly t = true ∧ Q = fun _ => iprop(True)⌝ ∨
        (⌜txn.txnReadonly t = true ∧ txn.txnSerializable t = false⌝ ∗ kvReadAu γr.kv Q) ∨
        (⌜txn.txnReadonly t = false ∧ (txn.txnPlain t ∨ (ρ.kv.lm = .revocable ∧ txnPlainL t)) ∧
            txnNestOk t⌝ ∗
          v3rpc.kvOpAuOn T E ρ (auth.mdTokenOf md) (.txn t) Q)) ∗
      ∃ (c : w64) (F : mvcc.Log) (n : Nat), committedAtLeast γr c ∗
      srvApi.kvLogLb E.γs F ∗ auth.authPubLbM E.authMode n ∗
      ∀ m : TxnRespM, txnReplied E ρ.rd γr c F t Q cid mid m -∗
        txnAuthOn T E ρ γr c n (auth.mdTokenOf md) t -∗ Φ m)

end defsHF

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]


/-- **`etcdTxnSpecOnW` at the messages' models** (S2, heap-free vocabulary, 2026-11-23: the spec is
`etcdTxnSpecOnW`, over the models alone, what a service table holds; this is its form at the message
types). -/
def etcdTxnSpecOn (T : IProp GF) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (cid mid : w64) :
    GrpcSpecMd (GF := GF) pbTxnRequestU pbTxnResponse :=
  etcdTxnSpecOnW T E ρ γr cid mid

/-! ### The KV methods' specs in the auth mode `on` (the auth component's stage 5)

One spec per method over the mode, as the server's rows (`v3rpc.kvOpAuM`): with auth on the facts
of the `…SpecOn` texts, with auth off those of `etcd…Spec` (`KVService.lean`), each gated by the mode
(`⌜on = true⌝ → …`, `⌜on = false⌝ → …`). The two texts stay, as its views (`etcdPutSpecM_true`,
`etcdPutSpecM_false`, ...). -/

end defs

section defsHF
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF] [GoLocalContext]
variable [sem : go.Semantics]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
attribute [local instance] GooseGlobalGS.gooseInvGS

/-- **etcd's `Put` in the auth mode `on`**: the update by `v3rpc.kvOpAuM`; the reply with the
revision's lower bound with auth off, with the put's grant with auth on. The error outcome (kvscw P4,
#84; T2's arms with auth off, T4's `□ ∀ d, Ψe d` with auth on): at every description but the KV
refusals' (`kvRefusalDescs`); at key-not-found's only with the update fired at a state where the put
is refused (`putRefusedAt`: a flagged put of a missing key, `ErrKeyNotFound` at the apply). The two
outcomes, reply and refusal, are alternatives (`∧`). (error reasons, 2026-12-22) With auth on, at lease `0`, the
error outcome is told what the description says of the request (`v3rpc.putRefusedD`), at a prefix of the requested
log past the caller's lower bound `L₁` (`[]`: none). -/
def etcdPutSpecMW (on : Bool) (T : IProp GF) (E : apply.AEnv GF) (ρ : ReqNames) (cid mid : w64) :
    GrpcMd → OpFull → (PutRespM → IProp GF) → (GoString → IProp GF) → IProp GF :=
  fun md (o : OpFull) (Φ : PutRespM → IProp GF) (Ψe : GoString → IProp GF) =>
    iprop(∃ L₁ : List EntryModel, (⌜L₁ = []⌝ ∨ srvReqLogLb ρ.raft L₁) ∗
      (□ ∀ d, ⌜on = true ∨ d ∉ go_etcd_io.etcd.cache.v3.kvRefusalDescs⌝ →
        (⌜on = true ∧ o.leaseID = W64 0⌝ → v3rpc.putRefusedD T E.authMode ρ (auth.mdTokenOf md) o L₁ d) -∗ Ψe d) ∗
      ∃ F : mvcc.Log, srvApi.kvLogLb E.γs F ∗
      ∃ Q : KVState → IProp GF, ⌜o.leaseID = W64 0 ∨ (on = true ∧ ρ.kv.lm = .revocable)⌝ ∗
        v3rpc.kvOpAuM on T E ρ (auth.mdTokenOf md) (.put o) Q ∗
        ((∀ m : PutRespM, putReplied E ρ.rd F o Q cid mid m -∗
          (⌜on = false⌝ → kvRevLb ρ.rd.kv m.hdr.revision) -∗
          (⌜on = true⌝ → v3rpc.writeGrantOn T E ρ (auth.mdTokenOf md) (irrPut o)) -∗ Φ m) ∧
         ((∃ σ : KVState, Q σ ∗ ⌜putRefusedAt o σ⌝) -∗
          Ψe go_etcd_io.etcd.cache.v3.keyNotFoundDesc)))

end defsHF

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]


/-- **`etcdPutSpecMW` at the messages' models** (S2, heap-free vocabulary, 2026-11-23: the spec is
`etcdPutSpecMW`, over the models alone, what a service table holds; this is its form at the message
types). -/
def etcdPutSpecM (on : Bool) (T : IProp GF) (E : apply.AEnv GF) (ρ : ReqNames) (cid mid : w64) :
    GrpcSpecMd (GF := GF) pbPutRequestU pbPutResponse :=
  etcdPutSpecMW on T E ρ cid mid

/-- **`etcdPutSpecM` within the cluster's workload `wl`** (FIT (A) step 2, #81): the put within `wl`, what the
handler at `wl` asks (`v3rpc.srvKVAnsM … wl …`). -/
def etcdPutSpecMWl (on : Bool) (T : IProp GF) (E : apply.AEnv GF) (ρ : ReqNames) (wl : Option KVWl)
    (cid mid : w64) : GrpcSpecMd (GF := GF) pbPutRequestU pbPutResponse :=
  fun md o Φ Ψe => iprop(⌜KVOp.inWO wl (.put o)⌝ ∗ etcdPutSpecM on T E ρ cid mid md o Φ Ψe)

end defs

section defsHF
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF] [GoLocalContext]
variable [sem : go.Semantics]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
attribute [local instance] GooseGlobalGS.gooseInvGS

/-- **etcd's `DeleteRange` in the auth mode `on`**: the update by `v3rpc.kvOpAuM`; the reply with the delete's
grant with auth on. (DRAFT, k8s etcd3 7c-1b, HS-4: the caller's error outcome at every description, `□ ∀ d, Ψe d`: no information on an error) -/
def etcdDeleteSpecMW (on : Bool) (T : IProp GF) (E : apply.AEnv GF) (ρ : ReqNames) (cid mid : w64) :
    GrpcMd → OpFull → (DelRespM → IProp GF) → (GoString → IProp GF) → IProp GF :=
  fun md (o : OpFull) (Φ : DelRespM → IProp GF) (Ψe : GoString → IProp GF) =>
    iprop((□ ∀ d, Ψe d) ∗ ∃ F : mvcc.Log, srvApi.kvLogLb E.γs F ∗
      ∃ Q : KVState → IProp GF,
        v3rpc.kvOpAuM on T E ρ (auth.mdTokenOf md) (.deleteRange o) Q ∗
        ∀ m : DelRespM, deleteReplied E ρ.rd F o Q cid mid m -∗
          (⌜on = true⌝ → v3rpc.writeGrantOn T E ρ (auth.mdTokenOf md) (irrDeleteRange o)) -∗ Φ m)

end defsHF

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]


/-- **`etcdDeleteSpecMW` at the messages' models** (S2, heap-free vocabulary, 2026-11-23: the spec
is `etcdDeleteSpecMW`, over the models alone, what a service table holds; this is its form at the
message types). -/
def etcdDeleteSpecM (on : Bool) (T : IProp GF) (E : apply.AEnv GF) (ρ : ReqNames) (cid mid : w64) :
    GrpcSpecMd (GF := GF) pbDeleteRangeRequestU pbDeleteRangeResponse :=
  etcdDeleteSpecMW on T E ρ cid mid

/-- **`etcdDeleteSpecM` within the cluster's workload `wl`** (FIT (A), #81 7457510385): the delete within `wl`,
what the handler at `wl` asks (`v3rpc.srvKVAnsM … wl …`). -/
def etcdDeleteSpecMWl (on : Bool) (T : IProp GF) (E : apply.AEnv GF) (ρ : ReqNames) (wl : Option KVWl)
    (cid mid : w64) : GrpcSpecMd (GF := GF) pbDeleteRangeRequestU pbDeleteRangeResponse :=
  fun md o Φ Ψe => iprop(⌜KVOp.inWO wl (.deleteRange o)⌝ ∗ etcdDeleteSpecM on T E ρ cid mid md o Φ Ψe)

end defs

section defsHF
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF] [GoLocalContext]
variable [sem : go.Semantics]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
attribute [local instance] GooseGlobalGS.gooseInvGS

/-- **etcd's `Range` in the auth mode `on`**: with a lower bound `n` of the published auth index,
the reply with the read's check with auth on. (DRAFT, k8s etcd3 7c-2 part 2, S6: the error
outcome at every description when the request's check refuses it, `v3rpc.rangeCheck`; at the
future revision's and the compacted one's descriptions, from the read's facts at the error,
`rangeErrReply`) (#101 item 6, 2026-12-22) Also at every other
description but the KV refusals' (`kvRefusalDescs`): the auth store's denial and the refusals are handlers'
descriptions since (`handlerDescs`); with auth on, told what the description says of the request
(`v3rpc.rangeRefusedD`; error reasons, 2026-12-22). The check's errors are neither a denial's nor an empty user's
(`authnNeverDescs`). -/
def etcdRangeSpecMW (on : Bool) (T : IProp GF) (E : apply.AEnv GF) (γr : ReadNames) (cid mid : w64) :
    GrpcMd → OpFull → (RangeRespM → IProp GF) → (GoString → IProp GF) → IProp GF :=
  fun md (o : OpFull) (Φ : RangeRespM → IProp GF) (Ψe : GoString → IProp GF) =>
    iprop(∃ (c : w64) (F : mvcc.Log) (Q : KVState → IProp GF) (n : Nat), committedAtLeast γr c ∗
      srvApi.kvLogLb E.γs F ∗ auth.authPubLbM E.authMode n ∗
      (⌜Q = fun _ => iprop(True)⌝ ∨ (⌜o.base.serializable = false⌝ ∗ kvReadAu γr.kv Q)) ∗
      (⌜v3rpc.rangeCheck o ≠ none⌝ -∗ □ ∀ d, ⌜d ∉ authnNeverDescs⌝ → Ψe d) ∗
      (□ ∀ d, ⌜d ≠ go_etcd_io.etcd.cache.v3.futureRevDesc⌝ → ⌜d ≠ go_etcd_io.etcd.cache.v3.compactedDesc⌝ →
        ⌜d ∉ go_etcd_io.etcd.cache.v3.kvRefusalDescs⌝ →
        (⌜on = true⌝ → v3rpc.rangeRefusedD T E.authMode γr c n (auth.mdTokenOf md) o d) -∗ Ψe d) ∗
      ((rangeErrReply E γr c F o Q (rangeFutureAt o) -∗ Ψe go_etcd_io.etcd.cache.v3.futureRevDesc) ∧
        (rangeErrReply E γr c F o Q (rangeCompactedAt o) -∗
          Ψe go_etcd_io.etcd.cache.v3.compactedDesc)) ∗
      ∀ m : RangeRespM, rangeReplyOk E γr c F o cid mid Q m -∗
        (⌜on = true⌝ → v3rpc.rangeAuthed T E γr c n (auth.mdTokenOf md) o) -∗ Φ m)

end defsHF

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]


/-- **`etcdRangeSpecMW` at the messages' models** (S2, heap-free vocabulary, 2026-11-23: the spec is
`etcdRangeSpecMW`, over the models alone, what a service table holds; this is its form at the
message types). -/
def etcdRangeSpecM (on : Bool) (T : IProp GF) (E : apply.AEnv GF) (γr : ReadNames) (cid mid : w64) :
    GrpcSpecMd (GF := GF) pbRangeRequest pbRangeResponse :=
  etcdRangeSpecMW on T E γr cid mid

end defs

section defsHF
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF] [GoLocalContext]
variable [sem : go.Semantics]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
attribute [local instance] GooseGlobalGS.gooseInvGS

/-- **The handler's refusal in the auth mode `on`**: `txnRefusal` with auth off; none with auth on, where
the error outcome stays T4's `□ ∀ d, Ψe d` and the auth-on servers' budgets are not tied to `etcdMaxTxnOps`
(kvscw P4, #84). -/
def txnRefusalM (on : Bool) (t : TxnModel) : Option v3rpc.CheckErr :=
  if on then none else txnRefusal t

/-- **etcd's `Txn` in the auth mode `on`**: a writing one's update by `v3rpc.kvOpAuM`, the
transaction plain or, at the revocable lease mode, plain but for its puts' leases (`txnPlainL`; in either
auth mode since the `Serve_dist`-cone change 1 (a), 2026-12-07); the reply with
the revision's lower bound with auth off, with the transaction's auth facts with auth on. The error
outcome (kvscw P4, #84; T3's arms with auth off, T4's `□ ∀ d, Ψe d` with auth on): a transaction the
handler's check refuses (`txnRefusal`) at its error's description, with no update; otherwise at every
description but the KV refusals' (`kvRefusalDescs`), at key-not-found's only with the update fired at a
state where the transaction is refused (`txnRefusedAt`), the reply and that refusal alternatives
(`∧`). -/
def etcdTxnSpecMW (on : Bool) (T : IProp GF) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames)
    (cid mid : w64) : GrpcMd → TxnModel → (TxnRespM → IProp GF) → (GoString → IProp GF) → IProp GF :=
  fun md (t : TxnModel) (Φ : TxnRespM → IProp GF) (Ψe : GoString → IProp GF) =>
    match txnRefusalM on t with
    | some e => iprop((□ ∀ d, ⌜on = true ∨ d ∉ go_etcd_io.etcd.cache.v3.kvRefusalDescs⌝ → Ψe d) ∗
        Ψe e.desc)
    | none =>
    iprop((□ ∀ d, ⌜on = true ∨ d ∉ go_etcd_io.etcd.cache.v3.kvRefusalDescs⌝ → Ψe d) ∗
      ⌜txn.txnReadonly t = true → txnModelIn t⌝ ∗
      ∃ Q : KVState → IProp GF,
      (⌜txn.txnReadonly t = true ∧ Q = fun _ => iprop(True)⌝ ∨
        (⌜txn.txnReadonly t = true ∧ txn.txnSerializable t = false⌝ ∗ kvReadAu γr.kv Q) ∨
        (⌜txn.txnReadonly t = false ∧
            (txn.txnPlain t ∨ (on = false ∧ txn.txnPlainK t) ∨ (ρ.kv.lm = .revocable ∧ txnPlainL t)) ∧
            txnNestOk t⌝ ∗
          v3rpc.kvOpAuM on T E ρ (auth.mdTokenOf md) (.txn t) Q)) ∗
      ∃ (c : w64) (F : mvcc.Log) (n : Nat), committedAtLeast γr c ∗
      srvApi.kvLogLb E.γs F ∗ auth.authPubLbM E.authMode n ∗
      ((∀ m : TxnRespM, txnReplied E ρ.rd γr c F t Q cid mid m -∗
        (⌜on = false⌝ → txnRevLb ρ.rd.kv t m) -∗
        (⌜on = true⌝ → txnAuthOn T E ρ γr c n (auth.mdTokenOf md) t) -∗ Φ m) ∧
       ((∃ σ : KVState, Q σ ∗ ⌜txnRefusedAt t σ⌝) -∗
        Ψe go_etcd_io.etcd.cache.v3.keyNotFoundDesc)))

end defsHF

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]


/-- **`etcdTxnSpecMW` at the messages' models** (S2, heap-free vocabulary, 2026-11-23: the spec is
`etcdTxnSpecMW`, over the models alone, what a service table holds; this is its form at the message
types). -/
def etcdTxnSpecM (on : Bool) (T : IProp GF) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames)
    (cid mid : w64) :
    GrpcSpecMd (GF := GF) pbTxnRequestU pbTxnResponse :=
  etcdTxnSpecMW on T E ρ γr cid mid

/-- **`etcdTxnSpecM` within the cluster's workload `wl`** (FIT (A) step 2, #81): a writing transaction's writes
within `wl`, what the handler at `wl` asks (`v3rpc.srvKVAnsM … wl …`). -/
def etcdTxnSpecMWl (on : Bool) (T : IProp GF) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames)
    (wl : Option KVWl) (cid mid : w64) :
    GrpcSpecMd (GF := GF) pbTxnRequestU pbTxnResponse :=
  fun md t Φ Ψe => iprop(⌜txn.txnReadonly t = false → KVOp.inWO wl (.txn t)⌝ ∗
    etcdTxnSpecM on T E ρ γr cid mid md t Φ Ψe)

end defs

section defsHF
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF] [GoLocalContext]
variable [sem : go.Semantics]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
attribute [local instance] GooseGlobalGS.gooseInvGS

/-- **etcd's `Compact` in the auth mode `on`**: specified with auth off only. With auth on Go's
`kvServer.Compact` first checks that the caller is admin (`key.go:139–142`, `isPermitted`), which no
spec here covers, so the spec is then vacuous (`etcdCompactSpec`'s with `⌜on = false⌝`). -/
def etcdCompactSpecMW (on : Bool) (E : apply.AEnv GF) (ρ : ReqNames) (cid mid : w64) :
    CompactReqM → (CompactRespM → IProp GF) → IProp GF :=
  fun o Φ => iprop(⌜on = false⌝ ∗ etcdCompactSpecW E ρ.rd cid mid o Φ)

end defsHF

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]


/-- **`etcdCompactSpecMW` at the messages' models** (S2, heap-free vocabulary, 2026-11-23: the spec
is `etcdCompactSpecMW`, over the models alone, what a service table holds; this is its form at the
message types). -/
def etcdCompactSpecM (on : Bool) (E : apply.AEnv GF) (ρ : ReqNames) (cid mid : w64) :
    GrpcSpec (GF := GF) pbCompactionRequestU pbCompactionResponse :=
  etcdCompactSpecMW on E ρ cid mid

/-! ### The KV methods' specs: the off and on texts as views of the spec over the mode

With auth on, the `…SpecOn` text gives the spec over the mode (the gates applied to `on = true`);
with auth off, `etcd…Spec`'s gives it after an update (the update `kvOpAu1` told no grant,
`v3rpc.kvDepOwnM_of_dep`; the auth index's lower bound `0`, `authPubLbM_zero`). A registration of
the spec over the mode is then one of either text (`isGrpcRpcMd_mono`, `isGrpcRpcMd_mono_upd`). -/

/-- An update told no grant is one in any mode (`v3rpc.kvDepOwnM_of_dep` at a write). -/
theorem kvOpAuM_of_au1 (on : Bool) (T : IProp GF) [Persistent T] (E : apply.AEnv GF) (ρ : ReqNames) (tok : Option GoString)
    (op : KVOp) (Q : KVState → IProp GF) :
    kvOpAu1 (GF := GF) ρ.rd.kv op Q ⊢ |==> v3rpc.kvOpAuM on T E ρ tok op Q := by
  iintro H
  imod srvReqLogLb_nil (GF := GF) ρ.raft with #H0
  imodintro
  iapply v3rpc.kvOpAuM_intro
  iexists []
  iframe H0
  unfold kvOpAu1
  iapply kvAu1_G $$ H

/-- With auth on, an update told the grant is one in the mode (`v3rpc.kvDepOwnM_true` at a write). -/
theorem kvOpAuM_of_on (T : IProp GF) [Persistent T] (E : apply.AEnv GF) (ρ : ReqNames)
    (tok : Option GoString) (op : KVOp) (Q : KVState → IProp GF) :
    v3rpc.kvOpAuOn (GF := GF) T E ρ tok op Q ⊢ v3rpc.kvOpAuM true T E ρ tok op Q := by
  unfold v3rpc.kvOpAuOn v3rpc.kvOpAuM
  iintro ⟨%G, Hconv, %L₀, #HL₀, Hau⟩
  iexists G
  iframe Hconv
  iexists L₀
  iframe HL₀
  iapply (kvAu1G_mono ρ.kv _ _ _ Q (fun σ => by iintro H; iapply H; ipureintro; first | rfl | trivial)) $$ Hau

theorem etcdPutSpecM_ofWhy (T : IProp GF) [Persistent T] (E : apply.AEnv GF) (ρ : ReqNames)
    (cid mid : w64) :
    ∀ md o Φ Ψe, etcdPutSpecOnWhy (GF := GF) T E ρ cid mid md o Φ Ψe ⊢ etcdPutSpecM true T E ρ cid mid md o Φ Ψe := by
  intro md o Φ Ψe
  unfold etcdPutSpecOnWhy etcdPutSpecOnWhyW etcdPutSpecM etcdPutSpecMW
  iintro ⟨%L₁, #HL₁, #HΨe, %F, #HF, %Q, %Hl, Hau, Hk⟩
  iexists L₁
  iframe HL₁
  isplitr
  · iintro !> %d - Hw
    iapply HΨe
    iintro %hl
    iapply Hw $$ %(And.intro rfl hl)
  iexists F
  iframe HF
  iexists Q
  isplitr
  · ipureintro; exact Hl.imp id (fun h => ⟨rfl, h⟩)
  isplitl [Hau]
  · iapply (kvOpAuM_of_on T E ρ _ _ Q) $$ Hau
  isplit
  · iintro %m Hm - Hg
    iapply Hk $$ Hm
    iapply Hg
    ipureintro; rfl
  · iintro -; iapply HΨe
    iintro -
    iapply v3rpc.putRefusedD_other (GF := GF) T E.authMode ρ (auth.mdTokenOf md) o L₁ _ (show go_etcd_io.etcd.cache.v3.keyNotFoundDesc ∉ authnNeverDescs by decide)

theorem etcdPutSpecM_true (T : IProp GF) [Persistent T] (E : apply.AEnv GF) (ρ : ReqNames)
    (cid mid : w64) :
    ∀ md o Φ Ψe, etcdPutSpecOn (GF := GF) T E ρ cid mid md o Φ Ψe ⊢ etcdPutSpecM true T E ρ cid mid md o Φ Ψe :=
  fun md o Φ Ψe => (etcdPutSpecOnWhyW_of T E ρ cid mid md o Φ Ψe).trans (etcdPutSpecM_ofWhy T E ρ cid mid md o Φ Ψe)

theorem etcdDeleteSpecM_true (T : IProp GF) [Persistent T] (E : apply.AEnv GF)
    (ρ : ReqNames) (cid mid : w64) :
    ∀ md o Φ Ψe, etcdDeleteSpecOn (GF := GF) T E ρ cid mid md o Φ Ψe ⊢
      etcdDeleteSpecM true T E ρ cid mid md o Φ Ψe := by
  intro md o Φ Ψe
  unfold etcdDeleteSpecOn etcdDeleteSpecOnW etcdDeleteSpecM etcdDeleteSpecMW
  iintro ⟨#HΨe, %F, #HF, %Q, Hau, Hk⟩
  iframe HΨe
  iexists F
  iframe HF
  iexists Q
  isplitl [Hau]
  · iapply (kvOpAuM_of_on T E ρ _ _ Q) $$ Hau
  iintro %m Hm Hg
  iapply Hk $$ Hm
  iapply Hg
  ipureintro; rfl

theorem etcdRangeSpecM_ofWhy (T : IProp GF) [Persistent T] (E : apply.AEnv GF)
    (γr : ReadNames) (cid mid : w64) :
    ∀ md o Φ Ψe, etcdRangeSpecOnWhy (GF := GF) T E γr cid mid md o Φ Ψe ⊢
      etcdRangeSpecM true T E γr cid mid md o Φ Ψe := by
  intro md o Φ Ψe
  unfold etcdRangeSpecOnWhy etcdRangeSpecOnWhyW etcdRangeSpecM etcdRangeSpecMW
  iintro ⟨%c, %F, %Q, %n, #Hc, #HF, #Hn, #HΨe, Hq, Hk⟩
  iexists c, F, Q, n
  iframe Hc HF Hn Hq
  isplitr
  · iintro - !> %d %hd
    iapply HΨe
    iapply v3rpc.rangeRefusedD_other (GF := GF) T E.authMode γr c n (auth.mdTokenOf md) o _ hd
  isplitr
  · iintro !> %d - - - Hw
    iapply HΨe
    iapply Hw
    ipureintro; rfl
  isplitr
  · isplit
    · iintro -; iapply HΨe
      iapply v3rpc.rangeRefusedD_other (GF := GF) T E.authMode γr c n (auth.mdTokenOf md) o _ (show go_etcd_io.etcd.cache.v3.futureRevDesc ∉ authnNeverDescs by decide)
    · iintro -; iapply HΨe
      iapply v3rpc.rangeRefusedD_other (GF := GF) T E.authMode γr c n (auth.mdTokenOf md) o _ (show go_etcd_io.etcd.cache.v3.compactedDesc ∉ authnNeverDescs by decide)
  iintro %m Hm Hg
  iapply Hk $$ Hm
  iapply Hg
  ipureintro; rfl

theorem etcdRangeSpecM_true (T : IProp GF) [Persistent T] (E : apply.AEnv GF)
    (γr : ReadNames) (cid mid : w64) :
    ∀ md o Φ Ψe, etcdRangeSpecOn (GF := GF) T E γr cid mid md o Φ Ψe ⊢
      etcdRangeSpecM true T E γr cid mid md o Φ Ψe :=
  fun md o Φ Ψe => (etcdRangeSpecOnWhyW_of T E γr cid mid md o Φ Ψe).trans
    (etcdRangeSpecM_ofWhy T E γr cid mid md o Φ Ψe)

theorem etcdTxnSpecM_true (T : IProp GF) [Persistent T] (E : apply.AEnv GF)
    (ρ : ReqNames) (γr : ReadNames) (cid mid : w64) :
    ∀ md t Φ Ψe, etcdTxnSpecOn (GF := GF) T E ρ γr cid mid md t Φ Ψe ⊢
      etcdTxnSpecM true T E ρ γr cid mid md t Φ Ψe := by
  intro md t Φ Ψe
  unfold etcdTxnSpecOn etcdTxnSpecOnW etcdTxnSpecM etcdTxnSpecMW
  rw [show txnRefusalM true t = none from rfl]
  simp only
  iintro ⟨#HΨe, %Hpl, %Q, Hd, %c, %F, %n, #Hc, #HF, #Hn, Hk⟩
  isplitr
  · iintro !> %d -; iapply HΨe
  isplitr
  · ipureintro; exact Hpl
  iexists Q
  isplitl [Hd]
  · icases Hd with (%H | ⟨%H, Ha⟩ | ⟨%H, Ha⟩)
    · ileft; ipureintro; exact H
    · iright; ileft; isplitr
      · ipureintro; exact H
      iexact Ha
    · iright; iright; isplitr
      · ipureintro; exact ⟨H.1, H.2.1.imp id Or.inr, H.2.2⟩
      iapply (kvOpAuM_of_on T E ρ _ _ Q) $$ Ha
  iexists c, F, n
  iframe Hc HF Hn
  isplit
  · iintro %m Hm - Hg
    iapply Hk $$ Hm
    iapply Hg
    ipureintro; trivial
  · iintro -; iapply HΨe

/-- `etcdPutSpecMWl` at no restriction is `etcdPutSpecM` (FIT (A) step 2). -/
theorem etcdPutSpecMWl_none (on : Bool) (T : IProp GF) (E : apply.AEnv GF) (ρ : ReqNames) (cid mid : w64) :
    ∀ md o Φ Ψe, etcdPutSpecM (GF := GF) on T E ρ cid mid md o Φ Ψe ⊢
      etcdPutSpecMWl on T E ρ none cid mid md o Φ Ψe := by
  intro md o Φ Ψe
  unfold etcdPutSpecMWl
  iintro H; iframe H; ipureintro; exact KVOp.inWO_none _

/-- `etcdDeleteSpecMWl` at no restriction is `etcdDeleteSpecM` (#81 7457510385). -/
theorem etcdDeleteSpecMWl_none (on : Bool) (T : IProp GF) (E : apply.AEnv GF) (ρ : ReqNames) (cid mid : w64) :
    ∀ md o Φ Ψe, etcdDeleteSpecM (GF := GF) on T E ρ cid mid md o Φ Ψe ⊢
      etcdDeleteSpecMWl on T E ρ none cid mid md o Φ Ψe := by
  intro md o Φ Ψe
  unfold etcdDeleteSpecMWl
  iintro H; iframe H; ipureintro; exact KVOp.inWO_none _

/-- `etcdTxnSpecMWl` at no restriction is `etcdTxnSpecM` (FIT (A) step 2). -/
theorem etcdTxnSpecMWl_none (on : Bool) (T : IProp GF) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames)
    (cid mid : w64) :
    ∀ md t Φ Ψe, etcdTxnSpecM (GF := GF) on T E ρ γr cid mid md t Φ Ψe ⊢
      etcdTxnSpecMWl on T E ρ γr none cid mid md t Φ Ψe := by
  intro md t Φ Ψe
  unfold etcdTxnSpecMWl
  iintro H; iframe H; ipureintro; exact fun _ => KVOp.inWO_none _

theorem etcdPutSpecM_false (T : IProp GF) [Persistent T] (E : apply.AEnv GF)
    (ρ : ReqNames) (cid mid : w64) :
    ∀ md o Φ Ψe, GrpcSpec.md (etcdPutSpec (GF := GF) E ρ.rd cid mid) md o Φ Ψe ⊢
      |==> etcdPutSpecM false T E ρ cid mid md o Φ Ψe := by
  intro md o Φ Ψe
  unfold GrpcSpec.md etcdPutSpec etcdPutSpecW etcdPutSpecM etcdPutSpecMW
  iintro ⟨⟨%F, #HF, %Q, %Hl, Hau, Hk⟩, #HΨe⟩
  imod (kvOpAuM_of_au1 _ T E ρ (auth.mdTokenOf md) (.put o) Q) $$ Hau with Hau
  imodintro
  iexists []
  isplitr
  · ileft; ipureintro; rfl
  isplitr
  · iintro !> %d - -; iapply HΨe
  iexists F
  iframe HF
  iexists Q
  isplitr
  · ipureintro; exact Or.inl Hl
  isplitl [Hau]
  · iexact Hau
  isplit
  · iintro %m Hm Hr -
    iapply Hk $$ Hm
    iapply Hr
    ipureintro; rfl
  · iintro -; iapply HΨe

/-- `etcdPutSpecE`'s caller meets the spec over the mode with auth off (T2's arms; the auth gate
`on = true` vacuous). -/
theorem etcdPutSpecE_M (T : IProp GF) [Persistent T] (E : apply.AEnv GF)
    (ρ : ReqNames) (cid mid : w64) :
    ∀ md o Φ Ψe, etcdPutSpecE (GF := GF) E ρ.rd cid mid md o Φ Ψe ⊢
      |==> etcdPutSpecM false T E ρ cid mid md o Φ Ψe := by
  intro md o Φ Ψe
  unfold etcdPutSpecE etcdPutSpecEW etcdPutSpecM etcdPutSpecMW
  iintro ⟨#HΨe, %F, #HF, %Q, %Hl, Hau, Hk⟩
  imod (kvOpAuM_of_au1 _ T E ρ (auth.mdTokenOf md) (.put o) Q) $$ Hau with Hau
  imodintro
  iexists []
  isplitr
  · ileft; ipureintro; rfl
  isplitr
  · iintro !> %d %hd -
    iapply HΨe
    ipureintro
    rcases hd with hd | hd
    · cases hd
    · exact hd
  iexists F
  iframe HF
  iexists Q
  isplitr
  · ipureintro; exact Or.inl Hl
  isplitl [Hau]
  · iexact Hau
  isplit
  · iintro %m Hm Hr -
    icases Hk with ⟨Hk, -⟩
    iapply Hk $$ Hm
    iapply Hr
    ipureintro; rfl
  · icases Hk with ⟨-, Hk⟩
    iexact Hk

theorem etcdDeleteSpecM_false (T : IProp GF) [Persistent T] (E : apply.AEnv GF)
    (ρ : ReqNames) (cid mid : w64) :
    ∀ md o Φ Ψe, GrpcSpec.md (etcdDeleteSpec (GF := GF) E ρ.rd cid mid) md o Φ Ψe ⊢
      |==> etcdDeleteSpecM false T E ρ cid mid md o Φ Ψe := by
  intro md o Φ Ψe
  unfold GrpcSpec.md etcdDeleteSpec etcdDeleteSpecW etcdDeleteSpecM etcdDeleteSpecMW
  iintro ⟨⟨%F, #HF, %Q, Hau, Hk⟩, #HΨe⟩
  imod (kvOpAuM_of_au1 _ T E ρ (auth.mdTokenOf md) (.deleteRange o) Q) $$ Hau with Hau
  imodintro
  iframe HΨe
  iexists F
  iframe HF
  iexists Q
  isplitl [Hau]
  · iexact Hau
  iintro %m Hm -
  iapply Hk $$ Hm

theorem etcdRangeSpecM_false [go_etcd_io.etcd.server.v3.etcdserver.Assumptions] (T : IProp GF) [Persistent T] (E : apply.AEnv GF)
    (γr : ReadNames) (cid mid : w64) :
    ∀ md o Φ Ψe, GrpcSpec.md (etcdRangeSpec (GF := GF) E γr cid mid) md o Φ Ψe ⊢
      |==> etcdRangeSpecM false T E γr cid mid md o Φ Ψe := by
  intro md o Φ Ψe
  unfold GrpcSpec.md etcdRangeSpec etcdRangeSpecW etcdRangeSpecM etcdRangeSpecMW
  iintro ⟨⟨%c, %F, %Q, #Hc, #HF, Hq, Hk⟩, #HΨe⟩
  imod (authPubLbM_zero (GF := GF) E.authMode) with #Hn
  imodintro
  iexists c, F, Q, 0
  iframe Hc HF Hn Hq
  isplitr
  · iintro - !> %d -; iapply HΨe
  isplitr
  · iintro !> %d - - - -; iapply HΨe
  isplitr
  · isplit
    · iintro -; iapply HΨe
    · iintro -; iapply HΨe
  iintro %m Hm -
  iapply Hk $$ Hm

/-- `etcdRangeSpecE`'s caller meets the spec over the mode with auth off (the auth index's lower
bound `0`, `authPubLbM_zero`; the auth gate `on = true` vacuous). -/
theorem etcdRangeSpecE_M [go_etcd_io.etcd.server.v3.etcdserver.Assumptions] (T : IProp GF) [Persistent T] (E : apply.AEnv GF)
    (γr : ReadNames) (cid mid : w64) :
    ∀ md o Φ Ψe, etcdRangeSpecE (GF := GF) E γr cid mid md o Φ Ψe ⊢
      |==> etcdRangeSpecM false T E γr cid mid md o Φ Ψe := by
  intro md o Φ Ψe
  unfold etcdRangeSpecE etcdRangeSpecEW etcdRangeSpecM etcdRangeSpecMW
  iintro ⟨%c, %F, %Q, #Hc, #HF, Hq, Hck, #Ho, He, Hk⟩
  imod (authPubLbM_zero (GF := GF) E.authMode) with #Hn
  imodintro
  iexists c, F, Q, 0
  iframe Hc HF Hn Hq He
  isplitl [Hck]
  · iintro %h
    ihave #Hck := Hck $$ %h
    iintro !> %d -; iapply Hck
  isplitr
  · iintro !> %d %h1 %h2 %h3 -
    iapply Ho $$ %d %h1 %h2 %h3
  iintro %m Hm -
  iapply Hk $$ Hm

/-- `etcdPutSpecM_false` within the workload. -/
theorem etcdPutSpecMWl_false (T : IProp GF) [Persistent T] (E : apply.AEnv GF)
    (ρ : ReqNames) (wl : Option KVWl) (cid mid : w64) :
    ∀ md o Φ Ψe, GrpcSpec.md (etcdPutSpecWl (GF := GF) E ρ.rd wl cid mid) md o Φ Ψe ⊢
      |==> etcdPutSpecMWl false T E ρ wl cid mid md o Φ Ψe := by
  intro md o Φ Ψe
  unfold GrpcSpec.md etcdPutSpecWl etcdPutSpecMWl
  iintro ⟨⟨%Hw, H⟩, #HΨe⟩
  imod (etcdPutSpecM_false T E ρ cid mid md o Φ Ψe) $$ [H] with H
  · unfold GrpcSpec.md; iframe H; iexact HΨe
  imodintro; iframe H; ipureintro; exact Hw

/-- **A caller of `etcdDeleteSpec` within `wl` meets `etcdDeleteSpecMWl` in any mode where the unrestricted
specs convert** (#81 7457510385; mode-generic: the mode's own conversion, e.g. `etcdDeleteSpecM_false`, is the
hypothesis). -/
theorem etcdDeleteSpecMWl_of_M (on : Bool) (T : IProp GF) (E : apply.AEnv GF)
    (ρ : ReqNames) (wl : Option KVWl) (cid mid : w64)
    (h : ∀ md o Φ Ψe, GrpcSpec.md (etcdDeleteSpec (GF := GF) E ρ.rd cid mid) md o Φ Ψe ⊢
      |==> etcdDeleteSpecM on T E ρ cid mid md o Φ Ψe) :
    ∀ md o Φ Ψe, GrpcSpec.md (etcdDeleteSpecWl (GF := GF) E ρ.rd wl cid mid) md o Φ Ψe ⊢
      |==> etcdDeleteSpecMWl on T E ρ wl cid mid md o Φ Ψe := by
  intro md o Φ Ψe
  unfold GrpcSpec.md etcdDeleteSpecWl etcdDeleteSpecMWl
  iintro ⟨⟨%Hw, H⟩, #HΨe⟩
  imod (h md o Φ Ψe) $$ [H] with H
  · unfold GrpcSpec.md; iframe H; iexact HΨe
  imodintro; iframe H; ipureintro; exact Hw

theorem etcdTxnSpecM_false [go_etcd_io.etcd.server.v3.etcdserver.Assumptions] (T : IProp GF) [Persistent T] (E : apply.AEnv GF)
    (ρ : ReqNames) (γr : ReadNames) (cid mid : w64) :
    ∀ md t Φ Ψe, GrpcSpec.md (etcdTxnSpec (GF := GF) E ρ.rd γr cid mid) md t Φ Ψe ⊢
      |==> etcdTxnSpecM false T E ρ γr cid mid md t Φ Ψe := by
  intro md t Φ Ψe
  unfold GrpcSpec.md etcdTxnSpec etcdTxnSpecW etcdTxnSpecM etcdTxnSpecMW
  rw [show txnRefusalM false t = txnRefusal t from rfl]
  cases hr : txnRefusal t with
  | some e =>
    simp only
    iintro ⟨-, #HΨe⟩
    imodintro
    isplitr
    · iintro !> %d -; iapply HΨe
    iapply HΨe
  | none =>
  simp only
  iintro ⟨⟨%Hpl, %Q, Hd, %c, %F, #Hc, #HF, Hk⟩, #HΨe⟩
  imod (authPubLbM_zero (GF := GF) E.authMode) with #Hn
  ihave Hd : iprop(|==> ((⌜txn.txnReadonly t = true ∧ Q = fun _ => iprop(True)⌝ ∨
        (⌜txn.txnReadonly t = true ∧ txn.txnSerializable t = false⌝ ∗ kvReadAu γr.kv Q) ∨
        (⌜txn.txnReadonly t = false ∧
            (txn.txnPlain t ∨ (True ∧ txn.txnPlainK t) ∨ (ρ.kv.lm = .revocable ∧ txnPlainL t)) ∧
            txnNestOk t⌝ ∗
          v3rpc.kvOpAuM false T E ρ (auth.mdTokenOf md) (.txn t) Q)))) $$ [Hd]
  · icases Hd with (%H | ⟨%H, Ha⟩ | ⟨%H, Ha⟩)
    · imodintro; ileft; ipureintro; exact H
    · imodintro; iright; ileft; isplitr
      · ipureintro; exact H
      iexact Ha
    · imod (kvOpAuM_of_au1 _ T E ρ (auth.mdTokenOf md) (.txn t) Q) $$ Ha with Ha
      imodintro; iright; iright; isplitr
      · ipureintro; exact ⟨H.1, Or.inr (H.2.1.imp (fun h => ⟨trivial, h⟩) id), H.2.2⟩
      iexact Ha
  imod Hd with Hd
  imodintro
  isplitr
  · iintro !> %d -; iapply HΨe
  isplitr
  · ipureintro; exact Hpl
  iexists Q
  iframe Hd
  iexists c, F, 0
  iframe Hc HF Hn
  isplit
  · iintro %m Hm Hr -
    iapply Hk $$ Hm
    iapply Hr
    ipureintro; trivial
  · iintro -; iapply HΨe

/-- `etcdTxnSpecE`'s caller meets the spec over the mode with auth off (T3's arms; the auth gate
`on = true` vacuous). -/
theorem etcdTxnSpecE_M (T : IProp GF) [Persistent T] (E : apply.AEnv GF)
    (ρ : ReqNames) (γr : ReadNames) (cid mid : w64) :
    ∀ md t Φ Ψe, etcdTxnSpecE (GF := GF) E ρ.rd γr cid mid md t Φ Ψe ⊢
      |==> etcdTxnSpecM false T E ρ γr cid mid md t Φ Ψe := by
  intro md t Φ Ψe
  unfold etcdTxnSpecE etcdTxnSpecEW etcdTxnSpecM etcdTxnSpecMW
  rw [show txnRefusalM false t = txnRefusal t from rfl]
  cases hr : txnRefusal t with
  | some e =>
    simp only
    iintro ⟨#HΨe, He⟩
    imodintro
    iframe He
    iintro !> %d %hd
    iapply HΨe
    ipureintro
    rcases hd with hd | hd
    · cases hd
    · exact hd
  | none =>
  simp only
  iintro ⟨#HΨe, %Hin, %Q, Hd, %c, %F, #Hc, #HF, Hk⟩
  imod (authPubLbM_zero (GF := GF) E.authMode) with #Hn
  ihave Hd : iprop(|==> ((⌜txn.txnReadonly t = true ∧ Q = fun _ => iprop(True)⌝ ∨
        (⌜txn.txnReadonly t = true ∧ txn.txnSerializable t = false⌝ ∗ kvReadAu γr.kv Q) ∨
        (⌜txn.txnReadonly t = false ∧
            (txn.txnPlain t ∨ (True ∧ txn.txnPlainK t) ∨ (ρ.kv.lm = .revocable ∧ txnPlainL t)) ∧
            txnNestOk t⌝ ∗
          v3rpc.kvOpAuM false T E ρ (auth.mdTokenOf md) (.txn t) Q)))) $$ [Hd]
  · icases Hd with (%H | ⟨%H, Ha⟩ | ⟨%H, Ha⟩)
    · imodintro; ileft; ipureintro; exact H
    · imodintro; iright; ileft; isplitr
      · ipureintro; exact H
      iexact Ha
    · imod (kvOpAuM_of_au1 _ T E ρ (auth.mdTokenOf md) (.txn t) Q) $$ Ha with Ha
      imodintro; iright; iright; isplitr
      · ipureintro; exact ⟨H.1, Or.inr (H.2.1.imp (fun h => ⟨trivial, h⟩) id), H.2.2⟩
      iexact Ha
  imod Hd with Hd
  imodintro
  isplitr
  · iintro !> %d %hd
    iapply HΨe
    ipureintro
    rcases hd with hd | hd
    · cases hd
    · exact hd
  isplitr
  · ipureintro; exact Hin
  iexists Q
  iframe Hd
  iexists c, F, 0
  iframe Hc HF Hn
  isplit
  · iintro %m Hm Hr -
    icases Hk with ⟨Hk, -⟩
    iapply Hk $$ Hm
    iapply Hr
    ipureintro; trivial
  · icases Hk with ⟨-, Hk⟩
    iexact Hk

/-- `etcdTxnSpecM_false` within the workload. -/
theorem etcdTxnSpecMWl_false [go_etcd_io.etcd.server.v3.etcdserver.Assumptions] (T : IProp GF) [Persistent T]
    (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (wl : Option KVWl) (cid mid : w64) :
    ∀ md t Φ Ψe, GrpcSpec.md (etcdTxnSpecWl (GF := GF) E ρ.rd γr wl cid mid) md t Φ Ψe ⊢
      |==> etcdTxnSpecMWl false T E ρ γr wl cid mid md t Φ Ψe := by
  intro md t Φ Ψe
  unfold GrpcSpec.md etcdTxnSpecWl etcdTxnSpecMWl
  iintro ⟨⟨%Hw, H⟩, #HΨe⟩
  imod (etcdTxnSpecM_false T E ρ γr cid mid md t Φ Ψe) $$ [H] with H
  · unfold GrpcSpec.md; iframe H; iexact HΨe
  imodintro; iframe H; ipureintro; exact Hw

/-- `etcdPutSpecEWl`'s caller meets the spec over the mode with auth off within the workload
(`etcdPutSpecE_M`, the bound passed on). -/
theorem etcdPutSpecEWl_M (T : IProp GF) [Persistent T] (E : apply.AEnv GF)
    (ρ : ReqNames) (wl : Option KVWl) (cid mid : w64) :
    ∀ md o Φ Ψe, etcdPutSpecEWl (GF := GF) E ρ.rd wl cid mid md o Φ Ψe ⊢
      |==> etcdPutSpecMWl false T E ρ wl cid mid md o Φ Ψe := by
  intro md o Φ Ψe
  unfold etcdPutSpecEWl etcdPutSpecMWl
  iintro ⟨%Hw, H⟩
  imod (etcdPutSpecE_M T E ρ cid mid md o Φ Ψe) $$ H with H
  imodintro; iframe H; ipureintro; exact Hw

/-- `etcdTxnSpecEWl`'s caller meets the spec over the mode with auth off within the workload
(`etcdTxnSpecE_M`, the bound passed on). -/
theorem etcdTxnSpecEWl_M (T : IProp GF) [Persistent T] (E : apply.AEnv GF)
    (ρ : ReqNames) (γr : ReadNames) (wl : Option KVWl) (cid mid : w64) :
    ∀ md t Φ Ψe, etcdTxnSpecEWl (GF := GF) E ρ.rd γr wl cid mid md t Φ Ψe ⊢
      |==> etcdTxnSpecMWl false T E ρ γr wl cid mid md t Φ Ψe := by
  intro md t Φ Ψe
  unfold etcdTxnSpecEWl etcdTxnSpecMWl
  iintro ⟨%Hw, H⟩
  imod (etcdTxnSpecE_M T E ρ γr cid mid md t Φ Ψe) $$ H with H
  imodintro; iframe H; ipureintro; exact Hw

theorem etcdCompactSpecM_false (E : apply.AEnv GF) (ρ : ReqNames)
    (cid mid : w64) :
    ∀ md o Φ Ψe, GrpcSpec.md (etcdCompactSpec (GF := GF) E ρ.rd cid mid) md o Φ Ψe ⊢
      |==> GrpcSpec.md (etcdCompactSpecM false E ρ cid mid) md o Φ Ψe := by
  intro md o Φ Ψe
  unfold GrpcSpec.md etcdCompactSpecM etcdCompactSpecMW etcdCompactSpec
  iintro ⟨H, #Hd⟩
  imodintro
  isplitl [H]
  · iframe H
    ipureintro; rfl
  · iexact Hd

/-- **A client write's grant** (persistent; the auth-mode merge's 5a, 2026-10-29): the write's grant
(`v3rpc.opGrantT`) at the token of some attempt of the call on `conn` with a context of outgoing
metadata `om` (the caller does not know which attempt's metadata the server saw). (errdesc stage 1,
2026-11-20: indexed by the metadata `om`, until then by the context, through the pure
`metadata.outgoingOf`.) -/
def clientGrant (T : IProp GF) (E : apply.AEnv GF) (ρ : ReqNames) (conn : Loc) (om : GrpcMd)
    (op : KVOp) (L₀ : List EntryModel) (σ : KVState) : IProp GF :=
  iprop(∃ md, clientAttemptMd conn om md ∗ v3rpc.opGrantT T E ρ (auth.mdTokenOf md) op L₀ σ)

/-- **A client write's update with auth on** (5a): `v3rpc.kvOpAuOn`'s, fired at most once, at a
lower bound `L₀` of the requested log the caller holds, told the grant of some attempt
(`clientGrant`) when it fires. -/
def clientOpAuOn (T : IProp GF) (E : apply.AEnv GF) (ρ : ReqNames) (conn : Loc) (om : GrpcMd)
    (op : KVOp) (Q : KVState → IProp GF) : IProp GF :=
  iprop(∃ L₀ : List EntryModel, srvReqLogLb ρ.raft L₀ ∗
    kvAu1G ρ.kv (kvOpStep op) (clientGrant T E ρ conn om op L₀) Q)

/-- Specialize the update to an attempt before choosing a header conversion.
LeaseGrant uses the same conversion for every ID the server could assign. -/
theorem clientOpAuOn_attempt_grant (T : IProp GF) [Persistent T] (E : apply.AEnv GF) (ρ : ReqNames) (conn : Loc)
    (om : GrpcMd) (md : GrpcMd) (op : KVOp) (Q : KVState → IProp GF) :
    clientAttemptMd conn om md ⊢ clientOpAuOn (GF := GF) T E ρ conn om op Q -∗
      ∃ L₀ : List EntryModel, srvReqLogLb ρ.raft L₀ ∗
        kvAu1G ρ.kv (kvOpStep op) (v3rpc.opGrantT T E ρ (auth.mdTokenOf md) op L₀) Q := by
  unfold clientOpAuOn
  iintro #Hmd ⟨%L₀, #H0, Hau⟩
  iexists L₀
  iframe H0
  have h : ∀ σ, clientAttemptMd conn om md ∗ v3rpc.opGrantT T E ρ (auth.mdTokenOf md) op L₀ σ ⊢
      clientGrant T E ρ conn om op L₀ σ := by
    intro σ
    unfold clientGrant
    iintro ⟨#Hmd, Hg⟩
    iexists md
    iframe Hg Hmd
  iapply (kvAu1G_mono_with ρ.kv (kvOpStep op) (clientGrant T E ρ conn om op L₀)
    (v3rpc.opGrantT T E ρ (auth.mdTokenOf md) op L₀) Q (clientAttemptMd conn om md) h) $$ [Hmd Hau]
  iframe Hmd Hau

/-- A client's update is one at the token of each of its attempts. -/
theorem clientOpAuOn_attempt (T : IProp GF) [Persistent T] (E : apply.AEnv GF) (ρ : ReqNames) (conn : Loc)
    (om : GrpcMd) (md : GrpcMd) (op : KVOp) (Q : KVState → IProp GF) :
    clientAttemptMd conn om md ⊢ clientOpAuOn (GF := GF) T E ρ conn om op Q -∗
      v3rpc.kvOpAuOn T E ρ (auth.mdTokenOf md) op Q := by
  iintro #Hmd Hau
  iapply v3rpc.kvOpAuOn_intro
  iapply clientOpAuOn_attempt_grant T E ρ conn om md op Q $$ Hmd Hau

/-- An update not told the grant is one (at the empty lower bound). -/
theorem clientOpAuOn_of_au1 (T : IProp GF) [Persistent T] (E : apply.AEnv GF) (ρ : ReqNames) (conn : Loc)
    (om : GrpcMd) (op : KVOp) (Q : KVState → IProp GF) :
    kvOpAu1 (GF := GF) ρ.kv op Q ⊢ |==> clientOpAuOn T E ρ conn om op Q := by
  iintro H
  imod srvReqLogLb_nil (GF := GF) ρ.raft with #H0
  imodintro
  unfold clientOpAuOn
  iexists []
  iframe H0
  unfold kvOpAu1
  iapply kvAu1_G $$ H

/-- **A transaction's update with auth on** (5a): `txnUpdAt`'s, a writing one's update told the
grant of some attempt of the call (`clientOpAuOn`). -/
def txnUpdAtOn (T : IProp GF) (E : apply.AEnv GF) (ρ : ReqNames) (conn : Loc) (om : GrpcMd)
    (γr : ReadNames) (t : TxnModel) (Q : KVState → IProp GF) : IProp GF :=
  iprop(⌜txn.txnReadonly t = true ∧ Q = fun _ => iprop(True)⌝ ∨
    (⌜txn.txnReadonly t = true ∧ txn.txnSerializable t = false⌝ ∗ kvReadAu γr.kv Q) ∨
    (⌜txn.txnReadonly t = false ∧ (txn.txnPlain t ∨ (ρ.kv.lm = .revocable ∧ txnPlainL t)) ∧
        txnNestOk t⌝ ∗
      clientOpAuOn T E ρ conn om (.txn t) Q))

/-- A writing transaction's update, from its shape and its update (L13). -/
theorem txnUpdAtOn_write (T : IProp GF) [Persistent T] (E : apply.AEnv GF) (ρ : ReqNames) (conn : Loc)
    (om : GrpcMd) (γr : ReadNames) (t : TxnModel) (Q : KVState → IProp GF)
    (h1 : txn.txnReadonly t = false) (h2 : txn.txnPlain t)
    (h4 : txnNestOk t) :
    clientOpAuOn (GF := GF) T E ρ conn om (.txn t) Q ⊢ txnUpdAtOn T E ρ conn om γr t Q := by
  iintro H
  unfold txnUpdAtOn
  iright; iright
  isplitl []
  · ipureintro; exact ⟨h1, Or.inl h2, h4⟩
  iexact H

section monoT
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-! ### O2: monotonicity in the TLS fact (2026-11-23)

Each KV table spec is antitone in `T`: a registration at `T1` (the server's, `srvTLSId s`) serves a
caller at `T2` (the table's, `⌜tls = true⌝`) when `□ (T1 -∗ T2)` (`isGrpcRpcMd_mono`, with
`srvTLSId_iff` at the server's config). -/

open Iris.ProofMode in
theorem txnAuthOn_mono (T1 T2 : IProp GF) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (c : w64)
    (n : Nat) (tok : Option GoString) (t : TxnModel) :
    iprop(□ (T1 -∗ T2)) ∗ txnAuthOn T1 E ρ γr c n tok t ⊢ txnAuthOn T2 E ρ γr c n tok t := by
  unfold txnAuthOn
  split
  · exact v3rpc.txnAuthed_mono T1 T2 E γr c n tok t
  · iintro ⟨#HT, %tw, %h, H⟩
    iexists tw
    isplitr
    · ipureintro; exact h
    iapply v3rpc.writeGrantOn_mono T1 T2
    iframe HT H

open Iris.ProofMode in
theorem etcdPutSpecOnW_mono (T1 T2 : IProp GF) (E : apply.AEnv GF) (ρ : ReqNames) (cid mid : w64)
    (md : GrpcMd) (o : OpFull) (Φ : PutRespM → IProp GF) (Ψe : GoString → IProp GF) :
    iprop(□ (T1 -∗ T2)) ∗ etcdPutSpecOnW T2 E ρ cid mid md o Φ Ψe ⊢ etcdPutSpecOnW T1 E ρ cid mid md o Φ Ψe := by
  unfold etcdPutSpecOnW
  iintro ⟨#HT, He, %F, HF, %Q, %hl, Hau, Hk⟩
  iframe He
  iexists F
  iframe HF
  iexists Q
  isplitr
  · ipureintro; exact hl
  isplitl [Hau]
  · iapply v3rpc.kvOpAuOn_mono T1 T2
    iframe HT Hau
  iintro %m Hr Hg
  iapply Hk $$ Hr
  iapply v3rpc.writeGrantOn_mono T1 T2
  iframe HT Hg

open Iris.ProofMode in
theorem etcdDeleteSpecOnW_mono (T1 T2 : IProp GF) (E : apply.AEnv GF) (ρ : ReqNames) (cid mid : w64)
    (md : GrpcMd) (o : OpFull) (Φ : DelRespM → IProp GF) (Ψe : GoString → IProp GF) :
    iprop(□ (T1 -∗ T2)) ∗ etcdDeleteSpecOnW T2 E ρ cid mid md o Φ Ψe ⊢
      etcdDeleteSpecOnW T1 E ρ cid mid md o Φ Ψe := by
  unfold etcdDeleteSpecOnW
  iintro ⟨#HT, He, %F, HF, %Q, Hau, Hk⟩
  iframe He
  iexists F
  iframe HF
  iexists Q
  isplitl [Hau]
  · iapply v3rpc.kvOpAuOn_mono T1 T2
    iframe HT Hau
  iintro %m Hr Hg
  iapply Hk $$ Hr
  iapply v3rpc.writeGrantOn_mono T1 T2
  iframe HT Hg

open Iris.ProofMode in
theorem etcdRangeSpecOnW_mono (T1 T2 : IProp GF) (E : apply.AEnv GF) (γr : ReadNames) (cid mid : w64)
    (md : GrpcMd) (o : OpFull) (Φ : RangeRespM → IProp GF) (Ψe : GoString → IProp GF) :
    iprop(□ (T1 -∗ T2)) ∗ etcdRangeSpecOnW T2 E γr cid mid md o Φ Ψe ⊢
      etcdRangeSpecOnW T1 E γr cid mid md o Φ Ψe := by
  unfold etcdRangeSpecOnW
  iintro ⟨#HT, He, %c, %F, %Q, %n, Hc, HF, Hp, HQ, Hk⟩
  iframe He
  iexists c, F, Q, n
  iframe Hc HF Hp HQ
  iintro %m Hr Ha
  iapply Hk $$ Hr
  iapply v3rpc.rangeAuthed_mono T1 T2
  iframe HT Ha

open Iris.ProofMode in
theorem etcdTxnSpecOnW_mono (T1 T2 : IProp GF) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames)
    (cid mid : w64) (md : GrpcMd) (t : TxnModel) (Φ : TxnRespM → IProp GF) (Ψe : GoString → IProp GF) :
    iprop(□ (T1 -∗ T2)) ∗ etcdTxnSpecOnW T2 E ρ γr cid mid md t Φ Ψe ⊢
      etcdTxnSpecOnW T1 E ρ γr cid mid md t Φ Ψe := by
  unfold etcdTxnSpecOnW
  iintro ⟨#HT, He, %hs, %Q, HQ, %c, %F, %n, Hc, HF, Hp, Hk⟩
  iframe He
  isplitr
  · ipureintro; exact hs
  iexists Q
  isplitl [HQ]
  · icases HQ with (HQ | (HQ | ⟨%h, Hau⟩))
    · ileft; iexact HQ
    · iright; ileft; iexact HQ
    · iright; iright
      isplitr
      · ipureintro; exact h
      iapply v3rpc.kvOpAuOn_mono T1 T2
      iframe HT Hau
  iexists c, F, n
  iframe Hc HF Hp
  iintro %m Hr Ha
  iapply Hk $$ Hr
  iapply txnAuthOn_mono T1 T2
  iframe HT Ha

open Iris.ProofMode in
theorem etcdPutSpecMW_mono (on : Bool) (T1 T2 : IProp GF) (E : apply.AEnv GF) (ρ : ReqNames)
    (cid mid : w64) (md : GrpcMd) (o : OpFull) (Φ : PutRespM → IProp GF) (Ψe : GoString → IProp GF) :
    iprop(□ (T1 -∗ T2)) ∗ etcdPutSpecMW on T2 E ρ cid mid md o Φ Ψe ⊢
      etcdPutSpecMW on T1 E ρ cid mid md o Φ Ψe := by
  unfold etcdPutSpecMW
  iintro ⟨#HT, %L₁, HL₁, #He, %F, HF, %Q, %hl, Hau, Hk⟩
  iexists L₁
  iframe HL₁
  isplitr
  · iintro !> %d %hd Hw
    iapply He $$ %d %hd
    iintro %h
    iapply v3rpc.putRefusedD_mono T1 T2
    iframe HT
    iapply Hw $$ %h
  iexists F
  iframe HF
  iexists Q
  isplitr
  · ipureintro; exact hl
  isplitl [Hau]
  · iapply v3rpc.kvOpAuM_mono on T1 T2
    iframe HT Hau
  isplit
  · iintro %m Hr Hl Hg
    icases Hk with ⟨Hk, -⟩
    iapply Hk $$ Hr Hl
    iintro %h
    iapply v3rpc.writeGrantOn_mono T1 T2
    iframe HT
    iapply Hg $$ %h
  · icases Hk with ⟨-, Hk⟩
    iexact Hk

open Iris.ProofMode in
theorem etcdDeleteSpecMW_mono (on : Bool) (T1 T2 : IProp GF) (E : apply.AEnv GF) (ρ : ReqNames)
    (cid mid : w64) (md : GrpcMd) (o : OpFull) (Φ : DelRespM → IProp GF) (Ψe : GoString → IProp GF) :
    iprop(□ (T1 -∗ T2)) ∗ etcdDeleteSpecMW on T2 E ρ cid mid md o Φ Ψe ⊢
      etcdDeleteSpecMW on T1 E ρ cid mid md o Φ Ψe := by
  unfold etcdDeleteSpecMW
  iintro ⟨#HT, He, %F, HF, %Q, Hau, Hk⟩
  iframe He
  iexists F
  iframe HF
  iexists Q
  isplitl [Hau]
  · iapply v3rpc.kvOpAuM_mono on T1 T2
    iframe HT Hau
  iintro %m Hr Hg
  iapply Hk $$ Hr
  iintro %h
  iapply v3rpc.writeGrantOn_mono T1 T2
  iframe HT
  iapply Hg $$ %h

open Iris.ProofMode in
theorem etcdRangeSpecMW_mono (on : Bool) (T1 T2 : IProp GF) (E : apply.AEnv GF) (γr : ReadNames)
    (cid mid : w64) (md : GrpcMd) (o : OpFull) (Φ : RangeRespM → IProp GF) (Ψe : GoString → IProp GF) :
    iprop(□ (T1 -∗ T2)) ∗ etcdRangeSpecMW on T2 E γr cid mid md o Φ Ψe ⊢
      etcdRangeSpecMW on T1 E γr cid mid md o Φ Ψe := by
  unfold etcdRangeSpecMW
  iintro ⟨#HT, %c, %F, %Q, %n, Hc, HF, Hp, HQ, He, #Ho, Hf, Hk⟩
  iexists c, F, Q, n
  iframe Hc HF Hp HQ He Hf
  isplitr
  · iintro !> %d %h1 %h2 %h3 Hw
    iapply Ho $$ %d %h1 %h2 %h3
    iintro %h
    iapply v3rpc.rangeRefusedD_mono T1 T2
    iframe HT
    iapply Hw $$ %h
  iintro %m Hr Ha
  iapply Hk $$ Hr
  iintro %h
  iapply v3rpc.rangeAuthed_mono T1 T2
  iframe HT
  iapply Ha $$ %h

open Iris.ProofMode in
theorem etcdTxnSpecMW_mono (on : Bool) (T1 T2 : IProp GF) (E : apply.AEnv GF) (ρ : ReqNames)
    (γr : ReadNames) (cid mid : w64) (md : GrpcMd) (t : TxnModel) (Φ : TxnRespM → IProp GF)
    (Ψe : GoString → IProp GF) :
    iprop(□ (T1 -∗ T2)) ∗ etcdTxnSpecMW on T2 E ρ γr cid mid md t Φ Ψe ⊢
      etcdTxnSpecMW on T1 E ρ γr cid mid md t Φ Ψe := by
  unfold etcdTxnSpecMW
  cases hr : txnRefusalM on t with
  | some e =>
    simp only
    iintro ⟨#HT, He⟩
    iexact He
  | none =>
  simp only
  iintro ⟨#HT, He, %hs, %Q, HQ, %c, %F, %n, Hc, HF, Hp, Hk⟩
  iframe He
  isplitr
  · ipureintro; exact hs
  iexists Q
  isplitl [HQ]
  · icases HQ with (HQ | (HQ | ⟨%h, Hau⟩))
    · ileft; iexact HQ
    · iright; ileft; iexact HQ
    · iright; iright
      isplitr
      · ipureintro; exact h
      iapply v3rpc.kvOpAuM_mono on T1 T2
      iframe HT Hau
  iexists c, F, n
  iframe Hc HF Hp
  isplit
  · iintro %m Hr Hl Ha
    icases Hk with ⟨Hk, -⟩
    iapply Hk $$ Hr Hl
    iintro %h
    iapply txnAuthOn_mono T1 T2
    iframe HT
    iapply Ha $$ %h
  · icases Hk with ⟨-, Hk⟩
    iexact Hk

end monoT

end defs

end client
end EtcdGrove
end Perennial
