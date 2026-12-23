/- Decoding preserves the protobuf nesting of a well-formed transaction
   reply, including the response operations of nested transactions. -/
module

public import Proof.go_etcd_io.etcd.client.v3.TxnRespCodec

@[expose] public section
namespace Perennial.EtcdGrove.grpcproxy
open EtcdPb

mutual
theorem replyOpDepth_model : ∀ c : RespOpC, respOpOkM c →
    respOpDepth c = opRespMDepth (respOpToM c)
  | ⟨none, _⟩, h => by simp only [respOpOkM] at h
  | ⟨some (.range r), _⟩, h => by
    simp only [respOpOkM] at h
    simp [respOpDepth, rangeRespDepth, h, respOpToM, opRespMDepth]
  | ⟨some (.put r), _⟩, h => by
    simp only [respOpOkM] at h
    simp [respOpDepth, putRespDepth, h, respOpToM, opRespMDepth]
  | ⟨some (.delRange r), _⟩, h => by
    simp only [respOpOkM] at h
    simp [respOpDepth, delRangeRespDepth, h, respOpToM, opRespMDepth]
  | ⟨some (.txn t), _⟩, h => by
    simp only [respOpOkM] at h
    simp only [respOpDepth, respOpToM, opRespMDepth, replyDepth_model t h, txnRespMDepth]
    omega

theorem replyDepth_model : ∀ t : TxnRespC, txnRespOkM t →
    txnRespDepth t = txnRespMDepth (txnRespToM t)
  | .mk _ _ rs _, h => by
    simp only [txnRespOkM] at h
    simp only [txnRespDepth, h.1, ↓reduceIte, txnRespMDepth, txnRespToM,
      replyOpsDepth_model rs h.2]

theorem replyOpsDepth_model : ∀ cs : List RespOpC, respOpsOkM cs →
    respOpsDepth cs = opRespsMDepth (respOpsToM cs)
  | [], _ => by simp [respOpsDepth, respOpsToM, opRespsMDepth]
  | c :: cs, h => by
    simp only [respOpsOkM] at h
    simp only [respOpsDepth, respOpsToM, opRespsMDepth, replyOpDepth_model c h.1,
      replyOpsDepth_model cs h.2]
end

/-- The sender's depth bound also applies to the decoded reply. -/
theorem replyDepth (t u : TxnRespC) (ht : txnRespOkM t) (hu : txnRespOkM u)
    (he : txnRespToM t = txnRespToM u) : txnRespDepth t = txnRespDepth u := by
  rw [replyDepth_model t ht, replyDepth_model u hu, he]

end Perennial.EtcdGrove.grpcproxy
