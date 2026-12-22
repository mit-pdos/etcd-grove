/-
**A chunk of `rangeStream`, filled by the gRPC layer, is the registered stream reply** (#101 item 7,
handler stage, 2026-12-21; invariant I-N). Lean-first (no Rocq counterpart).

`EtcdServer.rangeStream` gives each chunk `resp` as `rangeChunkM resp c` (its fields read-only, its
runtime cells: `pbMsg` at every level, the key-values frozen as protobuf's `KeyValue`s, `kvRoC`), the
header's four ids owned for the gRPC layer; `headerFillingRangeStream.Send` fills them (`hdrFilled`)
before the stream's `Send`. Once filled, the ids freeze (`hdrFilled_freeze`, to `hdrIdsRo`), and the
chunk is a frozen `*pb.RangeStreamResponse` (`rangeChunkSend`: `pbRangeStreamResponse`'s `send`, at the
content `rangeChunkMsgOk` describes: the chunk's key-values, and on the last chunk its header of the
cluster `cid` and member `mid`, `Count` and `More`). This closes the gap `rangeStreamSend_of_lit` left
(it needed the reply owned).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RangeStreamChunk
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.PerTypeRangeStream
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.InvKV
public import Proof.go_etcd_io.etcd.client.v3.ReplySend

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3 EtcdPb

/-- **The wire content `m` of the chunk `c`, filled by the service of cluster `cid` and member `mid`**
(I-N): its `RangeResponse` present with no unknown fields (nor has the reply), its key-values `c.kvs`
(as protobuf's `KeyValue`s, with no unknown fields); on the last chunk (`c.fin = some (h, n, mo)`) a
header of the cluster `cid`, member `mid` and revision `h` (some raft term and leader), `Count` `n` and
`More` `mo`; before it no header, `Count` `0` and `More` `false`. -/
def rangeChunkMsgOk (c : RangeChunkM) (cid mid : w64) (m : RangeStreamRespC) : Prop :=
  ∃ r : RangeRespC, m = ⟨some r, []⟩ ∧ r.uf = [] ∧ r.kvs.map kvOfC = c.kvs ∧ (∀ k ∈ r.kvs, k.uf = []) ∧
    match c.fin with
    | none => r.header = none ∧ r.more = false ∧ r.count = W64 0
    | some (h, n, mo) =>
      (∃ t l : w64, r.header = some ⟨cid, mid, h, t, l, []⟩) ∧ r.more = mo ∧ r.count = n

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [pkg_pb : go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]
variable [pkg_mvccpb : go_etcd_io.etcd.api.v3.mvccpb.Assumptions]
variable [pkg_cl : go_etcd_io.etcd.client.v3.Assumptions]

/-- **A header's four ids, read-only, of the cluster `cid` and member `mid`** (I-N): what the gRPC
layer's filled ids (`v3rpc.hdrFilled`) freeze to (`hdrFilled_freeze`); `rangeChunkM`'s `Hd` at `Send`. -/
def hdrIdsRo (cid mid : w64) (hp : Loc) : IProp GF :=
  iprop(∃ (t l : w64),
    structFieldRef etcdserverpb.ResponseHeader go!"ClusterId" hp ↦□ cid ∗
    structFieldRef etcdserverpb.ResponseHeader go!"MemberId" hp ↦□ mid ∗
    structFieldRef etcdserverpb.ResponseHeader go!"RaftTerm" hp ↦□ t ∗
    structFieldRef etcdserverpb.ResponseHeader go!"LeaderId" hp ↦□ l)

instance hdrIdsRo_persistent (cid mid : w64) (hp : Loc) : Persistent (hdrIdsRo (GF := GF) cid mid hp) := by
  unfold hdrIdsRo; infer_instance

/-- **Filled ids freeze** (`v3rpc.hdrFilled` to `hdrIdsRo`). -/
theorem hdrFilled_freeze (hp : Loc) (cid mid : w64) (E : CoPset) :
    v3rpc.hdrFilled (GF := GF) hp cid mid ⊢ |={E}=> hdrIdsRo cid mid hp := by
  iunfold v3rpc.hdrFilled
  iintro ⟨-, %t, %l, Hc, Hm, Ht, Hl⟩
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Hc with #Hc
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Hm with #Hm
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Ht with #Ht
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Hl with #Hl
  imodintro
  iunfold hdrIdsRo
  iexists t, l
  iframe Hc Hm Ht Hl

/-- **A filled chunk is the registered stream reply** (the file header): `rangeChunkM` with the ids
read-only (`hdrIdsRo cid mid`) is `pbRangeStreamResponse`'s `send` at a content `rangeChunkMsgOk`
describes. -/
theorem rangeChunkSend (resp : Loc) (c : RangeChunkM) (cid mid : w64) :
    rangeChunkM (GF := GF) resp c (hdrIdsRo cid mid) ⊢
      ∃ m : RangeStreamRespC, (v3rpc.pbRangeStreamResponse (GF := GF)).send resp m ∗
        ⌜rangeChunkMsgOk c cid mid m⌝ := by
  iunfold rangeChunkM
  iintro ⟨%rr, %sl, %ps, %cs, %Hrespn, #HRR, %Hrrn, #HK, #Hsl, #Hkvs, #HpbS, #HpbR, #Hcs, %Hcsu, Hfin⟩
  ihave %Hcm := kvsRoC_kvsIs_agree ps cs c.kvs $$ Hcs Hkvs
  rcases c with ⟨kvs, _ | ⟨h, n, mo⟩⟩
  · icases Hfin with ⟨#Hh, #Hmo, #Hn⟩
    iexists ⟨some ⟨none, cs, false, W64 0, []⟩, []⟩
    isplitr
    · simp only [v3rpc.pbRangeStreamResponse, v3rpc.rangeStreamRespSend, rangeStreamRespRoC,
        rangeStreamRespSubs, optRangeResp, rangeRespRoC, rangeRespSubs, optHdr]
      isplitr
      · isplitr
        · ipureintro; exact Hrespn
        isplitr
        · iexists rr
          iframe HRR
          isplitr
          · ipureintro; exact Hrrn
          isplitr
          · iexists null, sl, ps
            iframe Hh HK Hsl Hmo Hn Hcs
            ipureintro; rfl
          iframe HpbR
          ipureintro; exact ufWire_nil _
        iframe HpbS
        ipureintro; exact ufWire_nil _
      ipureintro; rfl
    ipureintro
    exact ⟨_, rfl, rfl, Hcm, Hcsu, rfl, rfl, rfl⟩
  · icases Hfin with ⟨⟨%hp, #Hh, %Hhp, #Hrev, #HpbH, Hd⟩, #Hmo, #Hn⟩
    iunfold hdrIdsRo at Hd
    icases Hd with ⟨%t, %l, #Hc, #Hm, #Ht, #Hl⟩
    ihave #HR := hdrRoC_of_ro hp Hhp cid mid h t l $$ Hc Hm Hrev Ht Hl HpbH
    iexists ⟨some ⟨some ⟨cid, mid, h, t, l, []⟩, cs, mo, n, []⟩, []⟩
    isplitr
    · simp only [v3rpc.pbRangeStreamResponse, v3rpc.rangeStreamRespSend, rangeStreamRespRoC,
        rangeStreamRespSubs, optRangeResp, rangeRespRoC, rangeRespSubs, optHdr]
      isplitr
      · isplitr
        · ipureintro; exact Hrespn
        isplitr
        · iexists rr
          iframe HRR
          isplitr
          · ipureintro; exact Hrrn
          isplitr
          · iexists hp, sl, ps
            iframe Hh HK Hsl Hmo Hn HR Hcs
          iframe HpbR
          ipureintro; exact ufWire_nil _
        iframe HpbS
        ipureintro; exact ufWire_nil _
      ipureintro; rfl
    ipureintro
    exact ⟨_, rfl, rfl, Hcm, Hcsu, ⟨t, l, rfl⟩, rfl, rfl⟩

end lemmas

end EtcdGrove
end Perennial
