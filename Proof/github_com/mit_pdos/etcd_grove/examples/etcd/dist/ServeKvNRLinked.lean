/-
**`Serve_dist.kvNR.law`, as far as kvnr has it** (hServe kvnr item 3, 2026-12-10): `kvNRim.law` (the law
with G1d's premise on grpc-prometheus's interceptor, `KvNRGaps.lean`) from the named gaps:

* proved: the `Range` conjunct (`client.etcd_rangeRunNRV`, `client/v3/KvNRRangeLinked.lean`) and the
  `Txn` conjunct but for a writing transaction's error (`client.etcd_txnRunNRV`,
  `client/v3/KvNRTxnLinked.lean`);
* hypotheses (not proved): a writing transaction's error (`v3rpc.txnWriteNR.law`), and the `Put`,
  `DeleteRange` and `Compact` conjuncts (`Serve_dist.kvNR_put.gap`, `kvNR_delete.gap`,
  `kvNR_compact.gap`), which wait for the server's rows to record that an auth-off member refuses
  nothing (ledger drafts G2, G3, G4).

When G1d lands `kvNR.law` gains `kvNRim.law`'s premise and this gives it. A linking module.
Lean-first (no Rocq counterpart).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.KvNRGaps
public import Proof.go_etcd_io.etcd.client.v3.KvNRTxnLinked

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist

open Iris Iris.BI Iris.ProofMode Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver
  go_etcd_io.etcd.api.v3

section served
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [HasExt idIssueExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [v3rpc_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

/-- **`kvNRim.law` from the named gaps** (see the file header): `Range` and a read-only `Txn` proved,
a writing `Txn`'s error (`txnWriteNR.law`) and the `Put`, `DeleteRange`, `Compact` conjuncts taken. -/
theorem Serve_dist.kvNRim_law_of [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt netExt]
    [HasExt reflectExt] [github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Assumptions]
    [go_etcd_io.etcd.client.v3.Assumptions]
    (hW : v3rpc.txnWriteNR.law (GF := GF))
    (hP : Serve_dist.kvNR_put.gap (GF := GF) (hG := hG))
    (hD : Serve_dist.kvNR_delete.gap (GF := GF) (hG := hG))
    (hC : Serve_dist.kvNR_compact.gap (GF := GF) (hG := hG)) :
    Serve_dist.kvNRim.law (GF := GF) (hG := hG) := by
  intro p q s E ρ γr wl cid mid n il im iu γk hau hρ hk hrb HL hn
  iintro ⟨#Pv, #Ps, %Hany, #Hsrv, #Hsrd, #Hlb, #Hat, #HNR, #Hq, #Hil, #Him, #Hiu, #Hcca, #HiuNR,
    #HilNR, #HimNR, #Hb, #Hrp, #Hpin⟩
  ihave #H1 := hP p q s E ρ γr wl cid mid n il im iu γk hau hρ hk hrb HL hn $$ []
  · iframe #; ipureintro; exact Hany
  ihave #H2 := client.etcd_rangeRunNRV p q s E ρ γr wl cid mid n il im iu γk hau (client.kvSame_of_kvCongr hk) hrb HL $$ []
  · iframe #; ipureintro; exact Hany
  ihave #H3 := hD p q s E ρ γr wl cid mid n il im iu γk hau hρ hk hrb HL hn $$ []
  · iframe #; ipureintro; exact Hany
  ihave #H4 := client.etcd_txnRunNRVL hW p q s E ρ γr wl cid mid n il im iu γk hau hρ hk hrb HL hn $$ []
  · iframe #; ipureintro; exact Hany
  ihave #H5 := hC p q s E ρ γr wl cid mid n il im iu γk hau hρ hk hrb HL hn $$ []
  · iframe #; ipureintro; exact Hany
  imodintro
  isplitl []
  · iexact H1
  isplitl []
  · iexact H2
  isplitl []
  · iexact H3
  isplitl []
  · iexact H4
  iexact H5

end served

end etcd_dist
end EtcdGrove
end Perennial
