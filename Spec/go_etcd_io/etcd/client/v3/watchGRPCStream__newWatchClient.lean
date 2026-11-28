/-
`(*clientv3.watchGRPCStream).newWatchClient()` (`client/v3/watch.go`; (the watch slice's unit W-C). Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.InvWatch
public import Proof.go_etcd_io.etcd.client.v3.WatchRun
public import Proof.go_etcd_io.etcd.client.v3.WatchSend

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3 go_etcd_io.etcd.cache.v3 client

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

/-- **`w.newWatchClient()`** (D25: `run`'s start and every reconnection): closes the current
`resumec` (its generation `n` ends, `γend`; every goroutine of a substream resumes or has stopped)
and makes a new one of the next generation; waits for the substreams of `substreams` and
`resuming` (`joinSubstreams`) and takes what their goroutines left; resets their ids and queues
them all, the stopped ones too, in `resuming` (`l'`, the nils dropped), with a new empty
`substreams`; while it opens a gRPC watch stream (`openWatchClient`), closes the substreams whose
watch's context is done (`waitCancelSubstreams`); restarts a goroutine for each substream not
stopped (`serveSubstream`, from its resume revision). `run`'s knowledge (`S`, the substreams `U`)
becomes the reconnection's (`RunSt.reconnect`, every substream's phase `WPh.recon`: queued,
re-created on any next stream `γs'` and send queues `γq'` from its resume revision). On success
(etcd#21065) it makes the stream's send queues (`sendCreatec`, `sendBestEffortc`, from `run`'s
idle side `sendIdle`), starts `sendLoop` on them under `sendWg` and `recvLoop` on the stream as
`run`'s next epoch (D25: appended to `G.γep`, from `respc`'s position `sent.length`, with `respc`'s
producer side), and gives `run` its side of the send queues, nothing enqueued (`sendH`); on failure
`respc`'s producer side and the idle send side back and an error grpc's `status` accepts. -/
abbrev watchGRPCStream.newWatchClient.spec : Prop :=
  ∀ (V : WEnv GF) (G : WgsPrm GF) (callSl : GoSlice) (m0 : Loc) (s0 : GoSlice) (rc : Loc)
    (γrc : ChanNames) (n : Nat) (sent : List Loc) (eps : List EpInfo) (γs : StreamNames)
    (γq : GName) (S : RunSt) (U : GMap Loc Unit),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗
      isWGS V G callSl ∗
      wgsF G.wgs go!"substreams" ↦ m0 ∗ ownMap m0 (DFrac.own 1) S.M ∗
      wgsF G.wgs go!"resuming" ↦ s0 ∗ sliceOwn s0 S.l ∗
      wgsF G.wgs go!"resumec" ↦ rc ∗
      ownBroadcastChan rc γrc (monoNatLbOwn G.γend (n + 1)) .Pending ∗ monoNatAuthOwn G.γend 1 n ∗
      sspscProducer G.γr sent ∗ monoListAuthOwn G.γep 1 eps ∗
      ⌜gOk S U⌝ ∗ ghostMapAuth G.γws 1 U ∗ ([∗map] ws ↦ _u ∈ U, wsElem V G n γs γq S ws) ∗
      wgAdder G.wgs ∗ threadTok ∗ sendIdle G }}
    (App (Val (G.wgs @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.watchGRPCStream.ty @!! go!"newWatchClient")) (Val #()))
  {{ (err : GoInterface), RET #err;
      ∃ (m' : Loc) (s' : GoSlice) (rc' : Loc) (γrc' : ChanNames) (l' : List Loc),
      wgsF G.wgs go!"substreams" ↦ m' ∗ ownMap m' (DFrac.own 1) (∅ : GMap w64 Loc) ∗
      wgsF G.wgs go!"resuming" ↦ s' ∗ sliceOwn s' l' ∗
      wgsF G.wgs go!"resumec" ↦ rc' ∗
      ownBroadcastChan rc' γrc' (monoNatLbOwn G.γend (n + 2)) .Pending ∗
      monoNatAuthOwn G.γend 1 (n + 1) ∗
      ⌜gOk (S.reconnect l') U⌝ ∗ ghostMapAuth G.γws 1 U ∗
      -- (W3b) on any next stream and send queues, at any member (a queued substream reads none)
      (∀ (γs' : StreamNames) (γq' : GName) (i' : Nat),
        [∗map] ws ↦ _u ∈ U, wsElem (V.atIdx i') G (n + 1) γs' γq' (S.reconnect l') ws) ∗
      wgAdder G.wgs ∗ threadTok ∗
      ((⌜err = GoInterface.nil⌝ ∗ ∃ (γs' : StreamNames) (γq' : GName) (γc : GName),
        sendH V G γs' γq' [] ∗
        monoListAuthOwn G.γep 1 (eps ++ [((γs', sent.length, γc) : EpInfo)])) ∨
       (⌜err ≠ GoInterface.nil⌝ ∗ closeErrOk err ∗
        sspscProducer G.γr sent ∗ monoListAuthOwn G.γep 1 eps ∗ sendIdle G)) }}

end spec

end EtcdGrove
end Perennial
