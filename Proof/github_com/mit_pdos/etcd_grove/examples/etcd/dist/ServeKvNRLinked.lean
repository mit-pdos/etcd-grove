/-
**`Serve_dist.kvNR.law`, as far as kvnr has it** (hServe kvnr item 3, 2026-12-10): `kvNRim.law` (the law
with G1d's premise on grpc-prometheus's interceptor, `KvNRimLaw.lean`), proved, its conjuncts:

* the `Range` conjunct (`client.etcd_rangeRunNRV`, `client/v3/KvNRRangeLinked.lean`), the
  `Txn` conjunct (`client.etcd_txnRunNRVL`, `client/v3/KvNRTxnLinked.lean`; a writing transaction's
  error since 2026-12-12, G2 and G3′), the `Put` conjunct (`client.etcd_putRunNRVW`,
  `client/v3/KvNRPutLinked.lean`) and the `DeleteRange` conjunct (`client.etcd_deleteRunNRVW`,
  `client/v3/KvNRDeleteLinked.lean`), both since 2026-12-12;
* the `Compact` conjunct (`client.etcd_compactRunNRV`, `client/v3/KvNRCompactLinked.lean`; since 2026-12-12,
  hServe G4′).

When G1d lands `kvNR.law` gains `kvNRim.law`'s premise and this gives it. A linking module.
Lean-first (no Rocq counterpart).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.KvNRimLaw
public import Proof.go_etcd_io.etcd.client.v3.KvNRTxnLinked
public import Proof.go_etcd_io.etcd.client.v3.KvNRPutLinked
public import Proof.go_etcd_io.etcd.client.v3.KvNRDeleteLinked
public import Proof.go_etcd_io.etcd.client.v3.KvNRCompactLinked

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

/-- **`kvNRim.law`** (see the file header): its five conjuncts, `Put`, `Range`, `DeleteRange`, `Txn` and
`Compact`, each by its run chain with no refusal. -/
theorem Serve_dist.kvNRim_law_of [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt netExt]
    [HasExt reflectExt] [github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Assumptions]
    [go_etcd_io.etcd.client.v3.Assumptions] :
    Serve_dist.kvNRim.law (GF := GF) (hG := hG) := by
  intro p q s E ρ γr wl cid mid n il im iu γk hau hρ hk hrb HL hn
  iintro ⟨#Pv, #Ps, %Hany, #Hsrv, #Hsrd, #Hlb, #Hat, #HNR, #Hq, #Hil, #Him, #Hiu, #Hcca, #HiuNR,
    #HilNR, #HimNR, #Hb, #Hrp, #Hpin⟩
  ihave #H1 := client.etcd_putRunNRVW p q s E ρ γr wl cid mid n il im iu γk hau hρ hk hrb HL $$ []
  · iframe #; ipureintro; exact Hany
  ihave #H2 : iprop(□ ∀ fl : Nat → IProp GF, client.rangeFloorOk E fl -∗
      grpcRunNRMd (Req := pbRangeRequestU) (Rep := pbRangeResponse) (@! etcdserverpb._KV_Range_Handler)
        (interface.mkOk (go.GoType.PointerType
          go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty) #q) [il, im, iu]
        (client.neverNoSpace (client.etcdRangeSpecVF (GF := GF) γk fl))) $$ []
  · iintro !> %fl #Hfl
    ihave #H := client.etcd_rangeRunNRV p q s E ρ γr wl cid mid n il im iu γk fl hau (client.kvSame_of_kvCongr hk) hrb HL $$ []
    · iframe #; ipureintro; exact Hany
    iexact H
  ihave #H3 := client.etcd_deleteRunNRVW p q s E ρ γr wl cid mid n il im iu γk hau hρ hk hrb HL $$ []
  · iframe #; ipureintro; exact Hany
  ihave #H4 := client.etcd_txnRunNRVL p q s E ρ γr wl cid mid n il im iu γk hau hρ hk hrb HL hn $$ []
  · iframe #; ipureintro; exact Hany
  ihave #H5 := client.etcd_compactRunNRV p q s E ρ γr wl cid mid n il im iu γk hau hρ hk HL $$ []
  · iframe #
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
