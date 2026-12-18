/-
`batchTx.commit` (`batch_tx.go`). `t.commit(stop)` on the writer: nothing if nothing is pending (and not stopping); else bbolt's write transaction committed (`lg.Fatal` on an error), `pending` reset, and, unless stopping, a new write transaction begun over the new committed data.
Lean-first (no Rocq counterpart); see `InvBatch.lean` and `InvBackend.lean`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.backend.RegLemmas
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.InvBatch

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.storage.backend backend

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]

/-- (G1 (β), 2026-11-28: a stopping commit hands out `stopOutM` at the backend's mode tag: the commit invariant's
half in plain mode, nothing in crash mode. d6 (3b), 2026-12-07: unless stopping, the writer's contents synced
(`bSynced`: in crash mode the record and the payload resynced by the live writer, with the client's output), and the
certificate input at the committed data `st.C` the commit starts from. #92 landing 2a: a stop in the keep-open mode
`kp`, `defragNonBlocking`'s, commits as an ordinary commit (the registrations armed, the counter up) and begins nothing:
the batch lock's database at the new committed data, the open flag's quarter and bbolt's writer token come back.)
`t.commit(stop)` on the writer: nothing if nothing is pending (and not stopping); else bbolt's write transaction committed (`lg.Fatal` on an error), `pending` reset, and, unless stopping, a new write transaction begun over the new committed data. -/
abbrev backend.batchTx.commit.spec : Prop :=
  ∀ (γ : BNames) (P : BParams) (W Pk Pkh : IProp GF) (Pr : GMap GoString BktData → IProp GF) (Hk : Data → IProp GF) (b t db : Loc) (st : BSess) (stop : Bool) (n : Nat)
    (F : IProp GF) (md : BMode hlc GF) (kp : Bool), armStep γ P W Pk γ.db.ns F st.S n →
  mkStep P st.C st.S (dlR P st.dl) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗ isBackend γ P W Pk b Pr ∗
      -- (K-15, 2026-12-03) the backend's mode `md`, opened by the caller (its commit invariant and tag)
      cmtInvMH γ P W Pk Pkh Pr md Hk ∗ bModeTag γ md.tagOf ∗ bF go!"batchTx" b ↦□ t ∗ btW γ t st ∗ ownDBN db γ.db st.nm st.C ∗ txDB st.tx st.nm db ∗ sync.ownRWMutex (bF go!"mu" b) (bmGuard γ.db b) ∗
      -- (backend-snapshot B1) the batch lock's quarter of the open flag (the commit point opens the
      -- commit invariant), and a stop's payment (`stopPay`: the stop's commit stops the backend);
      -- (B2) otherwise a frame `F` with which the commit point, or a no-op, arms the snapshots'
      -- registrations (`armStep`; `F` kept whole), and a lower bound of the commit counter
      dghostVar γ.opn (DFrac.own (1 : Qp).half.half) false ∗
      -- (K-15) in crash mode, the certificate of the new committed data, with `F` (`cmtCert`; `F` given back
      -- at a stop too)
      (if stop then (if kp then iprop(F ∗ cntLb γ n) else iprop(stopPay γ ∗ F)) else iprop(F ∗ cntLb γ n)) ∗ cmtCertR γ P W Pkh Pr F st.C st.S md Hk ∗
      -- (B4) a reader's lower bound of the compaction keys' flag at the writer's contents with no read
      -- buffer, which the commit point leaves in the commit invariant (for a snapshot)
      fkRd γ P (st.S, ⟨∅, W64 0⟩) ∗ dpdHalf γ P st ∗
      ⌜st.pend = W64 0 → st.S = st.C⌝ }}
    (App (Val (btOf t @!! go.GoType.PointerType batchTx.ty @!! go!"commit")) (Val #stop))
  {{ RET #(); sync.ownRWMutex (bF go!"mu" b) (bmGuard γ.db b) ∗ dpdHalf γ P st ∗
      ((⌜st.pend = W64 0 ∧ stop = false⌝ ∗ btW γ t st ∗ ownDBN db γ.db st.nm st.C ∗ txDB st.tx st.nm db ∗
          dghostVar γ.opn (DFrac.own (1 : Qp).half.half) false ∗ F ∗ cntLb γ (n + 1) ∗ bSynced γ st.S) ∨
       (⌜¬ (st.pend = W64 0 ∧ stop = false)⌝ ∗ ownDBN db γ.db st.nm st.S ∗ pendOf t ↦ W64 0 ∗
        ∃ tx' : Loc, txFOf t ↦ tx' ∗
          (if stop then (if kp then iprop(dghostVar γ.opn (DFrac.own (1 : Qp).half.half) false ∗ F ∗ cntLb γ (n + 1) ∗ wrTok st.nm)
              else iprop(bStopped γ ∗ (∃ t, bModeTag γ t ∗ stopOutM γ t st.S) ∗ F))
           else iprop(ownWTx tx' st.nm st.S st.S ∗ txDB tx' st.nm db ∗
             dghostVar γ.opn (DFrac.own (1 : Qp).half.half) false ∗ F ∗ cntLb γ (n + 1) ∗ bSynced γ st.S)))) }}

end spec

end EtcdGrove
end Perennial
