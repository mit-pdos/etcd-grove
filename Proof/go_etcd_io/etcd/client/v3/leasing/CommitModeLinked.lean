/-
`leasingTxn_mode` (`InvLeasingWrites.lean`) as the deployed `Commit`'s premise `kmCommitMode`. Linking:
`KMTxn.lean`, which defines it, composes linked results. Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.leasing.InvLeasingWrites
public import Proof.go_etcd_io.etcd.client.v3.KMTxn

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace leasing

open Iris Iris.BI Iris.ProofMode mvcc client concurrency go_etcd_io.etcd.server.v3.etcdserver

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- `leasingTxn_mode` as the deployed `Commit`'s premise (`kv_txn_commit_km_mode`), at a KV that
grants leases. -/
theorem leasingTxn_commitMode (api : Loc) (γ : KMNames) (hl : γ.kv.lm = .revocable)
    {pfx : GoString} {U : TxnModel → Prop} (hU : ∀ t, U t → txn.txnPlainK (txnWireOf t))
    {t : TxnModel} (ht : leasingTxn pfx U t) :
    isKvL (GF := GF) api γ.kv none false ⊢ kmCommitMode api γ t := by
  obtain ⟨hro, hm⟩ := leasingTxn_mode hU ht
  iintro #Hw
  unfold kmCommitMode
  iright
  isplitl []
  · ipureintro; exact hro
  rcases hm with h | h
  · ileft; ipureintro; exact h
  · iright
    iframe Hw
    ipureintro; exact ⟨hl, h⟩

end leasing
end EtcdGrove
end Perennial
