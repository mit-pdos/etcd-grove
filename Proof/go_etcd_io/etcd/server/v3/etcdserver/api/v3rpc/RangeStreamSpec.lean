/-
Lean-first (no Rocq counterpart).

# The range stream's specification: what each chunk promises (#101 item 7, the method contract)

The server-streaming `/etcdserverpb.KV/RangeStream` sends one request up (`o`, at position `0`) and its
chunks down. Its stream specification (`rangeStreamSpec`, a `StreamSpec`) holds **one invariant over
the chunks sent so far** (ledger 2026-12-21, "the range stream's per-chunk promise"; I-R): the chunk
at position `j` (`rangeDn`) comes after the chunks `L` sent before it (`downLb`, `L.length = j`), whose
key-values number `rsKvsLen L`, and it is the slice of the range's result at that offset, from a read
`sv` of the store (`rangeStreamReadOk`: a lower bound of the store's log, at `o`'s revision), when `o`
is served exactly at `sv` (`rangeChunkAt`); the last chunk (`fin`) ends the result and carries the
read's header, `Count` and `More`. Its keys are in `o`'s range and `o`'s check passed
(`rangeStreamPassed`, auth-mediation M3).

The invariant is over all the chunks up to `m` at one read `sv` (the server pins the first page's
read, `rstream.rpin`; unpinned, two pages at revision `0` read different states): their key-values
concatenated (`rsKvs`) are a prefix of the result at `sv`, the whole result once the chunk with the
header (the last) is sent (`rsKvs_fin`). No per-stream ghost state is needed: `downLb` and `upAt` are
grpc's stream ghost (`InvGrpcStream.lean`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.RangeChunkSend
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__RangeStream

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3 EtcdPb

/-- **The key-values a chunk carries** (I-R), as the store's (`kvOfC`). -/
def rsMsgKvs (m : RangeStreamRespC) : List EtcdKv :=
  match m.resp with | some r => r.kvs.map kvOfC | none => []

/-- **The key-values the chunks `L` carry, concatenated** (I-R). -/
def rsKvs (L : List RangeStreamRespC) : List EtcdKv := L.flatMap rsMsgKvs

/-- **How many key-values the chunks `L` carry** (I-R): the offset of the chunk sent after them. -/
def rsKvsLen (L : List RangeStreamRespC) : Nat := (rsKvs L).length

theorem rsKvs_nil : rsKvs [] = [] := rfl

theorem rsKvs_snoc (L : List RangeStreamRespC) (m : RangeStreamRespC) :
    rsKvs (L ++ [m]) = rsKvs L ++ rsMsgKvs m := by
  simp [rsKvs]

/-- A chunk's message carries the chunk's key-values. -/
theorem rsMsgKvs_of_ok (c : RangeChunkM) (cid mid : w64) (m : RangeStreamRespC)
    (h : rangeChunkMsgOk c cid mid m) : rsMsgKvs m = c.kvs := by
  obtain ⟨r, rfl, -, hk, -⟩ := h
  exact hk

/-- **A chunk extends the prefix** (I-R): when the chunks `L` are the first `rsKvsLen L` key-values
of the result and `c`, carried by `m`, is the slice after them, `L ++ [m]` are its first
`rsKvsLen L + c.kvs.length`. -/
theorem rsKvs_step (o : OpFull) (sv : RangeRead) (L : List RangeStreamRespC) (m : RangeStreamRespC)
    (c : RangeChunkM) (hm : rsMsgKvs m = c.kvs)
    (hL : rsKvs L = (rstream.streamKvs o sv.st).take (rsKvsLen L))
    (hc : c.kvs = ((rstream.streamKvs o sv.st).drop (rsKvsLen L)).take c.kvs.length) :
    rsKvs (L ++ [m]) = (rstream.streamKvs o sv.st).take (rsKvsLen L + c.kvs.length) := by
  rw [rsKvs_snoc, hm, List.take_add, ← hL, ← hc]

/-- **At the last chunk the stream is the whole result** (I-R; what `checkStream` compares): the chunks
up to the one with the header carry the first `streamLen` key-values of the result at `sv`, the
key-values a `Range` of `o` at `sv` returns (a count-only request: `rsKvs_countOnly`). -/
theorem rsKvs_fin (o : OpFull) (sv : RangeRead) (L : List RangeStreamRespC) (m : RangeStreamRespC)
    (c : RangeChunkM) (h n : w64) (mo : Bool) (hco : o.base.countOnly = false)
    (hm : rsMsgKvs m = c.kvs) (hf : c.fin = some (h, n, mo))
    (hL : rsKvs L = (rstream.streamKvs o sv.st).take (rsKvsLen L))
    (hc : rangeChunkAt o sv (rsKvsLen L) c) :
    rsKvs (L ++ [m]) = (rstream.streamKvs o sv.st).take (rstream.streamLen o sv.st) := by
  unfold rangeChunkAt at hc
  split at hc
  · simp_all
  · obtain ⟨hk, hfin⟩ := hc
    rw [hf] at hfin
    obtain ⟨hlen, -⟩ := hfin
    rw [rsKvs_step o sv L m c hm hL hk, hlen]

/-- **A count-only stream carries no key-values** (I-R): its one chunk, the first. -/
theorem rsKvs_countOnly (o : OpFull) (sv : RangeRead) (L : List RangeStreamRespC) (m : RangeStreamRespC)
    (c : RangeChunkM) (hco : o.base.countOnly = true) (hm : rsMsgKvs m = c.kvs)
    (hL : rsKvs L = (rstream.streamKvs o sv.st).take (rsKvsLen L))
    (hc : rangeChunkAt o sv (rsKvsLen L) c) : rsKvs (L ++ [m]) = [] := by
  unfold rangeChunkAt at hc
  simp only [hco, ite_true] at hc
  obtain ⟨hk, h0, -⟩ := hc
  rw [h0, List.take_zero] at hL
  rw [rsKvs_snoc, hm, hk, hL, List.append_nil]

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [pkg_pb : go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]
variable [pkg_mvccpb : go_etcd_io.etcd.api.v3.mvccpb.Assumptions]
variable [pkg_cl : go_etcd_io.etcd.client.v3.Assumptions]

/-- **The chunk `m` at position `j` of the range stream `γs`** (I-R; the file header), for a caller
with the token `tok` at the deployment's auth setting `au`: the stream's request `o` (`upAt` at `0`),
the chunks `L` before it (`downLb`, `j` of them), a read `sv` of the store above some floor
(`rangeStreamReadOk`), `o`'s check passed (`rangeStreamPassed`), and `m` the chunk `c`
(`rangeChunkMsgOk`, of the server's cluster and member ids) whose keys are in `o`'s range; when `o` is
served exactly at `sv`, the chunks before `m` are the first `rsKvsLen L` key-values of the result at
`sv` and `c` the slice after them (`rangeChunkAt`): **one read for every chunk up to `m`**. -/
def rangeDn (au : Bool) (s : Loc) (E : apply.AEnv GF) (γs : StreamNames) (tok : Option GoString)
    (j : Nat) (m : RangeStreamRespC) : IProp GF :=
  iprop(∃ (o : OpFull) (L : List RangeStreamRespC) (F : mvcc.Log) (sv : RangeRead)
      (c : RangeChunkM) (n : Nat) (cid mid : w64),
    upAt (Req := v3rpc.pbRangeRequestS) γs 0 o ∗
    downLb (Rep := v3rpc.pbRangeStreamResponse) γs L ∗
    rangeStreamReadOk E F o sv ∗ rangeStreamPassed au s E n tok o ∗
    ⌜L.length = j ∧ rangeChunkMsgOk c cid mid m ∧
      (∀ kv ∈ c.kvs, auth.inRange o.key o.base.rangeEnd kv.key) ∧
      (rangeExact o sv → rsKvs L = (rstream.streamKvs o sv.st).take (rsKvsLen L) ∧
        rangeChunkAt o sv (rsKvsLen L) c)⌝)

instance rangeDn_persistent (au : Bool) (s : Loc) (E : apply.AEnv GF) [∀ l, Persistent (E.Nx l)]
    (γs : StreamNames) (tok : Option GoString) (j : Nat) (m : RangeStreamRespC) :
    Persistent (rangeDn au s E γs tok j m) := by
  unfold rangeDn
  haveI : ∀ o : OpFull, Persistent (upAt (GF := GF) (Req := v3rpc.pbRangeRequestS) γs 0 o) :=
    fun o => upAt_persistent (Req := v3rpc.pbRangeRequestS) γs 0 o
  haveI : ∀ L : List RangeStreamRespC,
      Persistent (downLb (GF := GF) (Rep := v3rpc.pbRangeStreamResponse) γs L) :=
    fun L => downLb_persistent (Rep := v3rpc.pbRangeStreamResponse) γs L
  infer_instance

/-- **The range stream's specification** (persistent; I-R): the server's content of each chunk is
`rangeDn`. -/
def rangeStreamSpec (au : Bool) (s : Loc) (E : apply.AEnv GF) (γs : StreamNames)
    (tok : Option GoString) (Dn : Nat → RangeStreamRespC → IProp GF) : IProp GF :=
  iprop(□ ∀ (j : Nat) (m : RangeStreamRespC), Dn j m ∗-∗ rangeDn au s E γs tok j m)

instance rangeStreamSpec_persistent (au : Bool) (s : Loc) (E : apply.AEnv GF) (γs : StreamNames)
    (tok : Option GoString) (Dn : Nat → RangeStreamRespC → IProp GF) :
    Persistent (rangeStreamSpec au s E γs tok Dn) := by
  unfold rangeStreamSpec; infer_instance

end spec

end EtcdGrove
end Perennial
