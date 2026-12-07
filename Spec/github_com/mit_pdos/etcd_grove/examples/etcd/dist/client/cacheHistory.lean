/- Lean-first (no Rocq counterpart).

`cacheHistory(c, nodes, nops)` (`examples/etcd/dist/client/watch.go`): the cache workload's clients, all at once
(perclient's `History`, `2w` clients of `nops` calls, `w = len(nodes)`, a counter clock): writer `id < w` Puts
through its machine `nodes[id]` (`remote.Do` with kvremote's codec, one attempt), reader `w ≤ id < 2w` gets
through the cache `c` (`cacheGet`); the inputs `cacheGen(w)`'s (`cacheInOk`, `CacheStore.lean`).

**The triple:** from the cache `c` (its fields, at the adapter's model over the cluster's KV, its prefix covering
txnwork's keys), the readers' pool of its store readers (`rdCtx`, `CacheRdPool.lean`, at the call slots), the
pending-writes invariant with lintest's `libState` at the model's start (`pendLibH γ tSeq.init`) and the boot's
lower bound of the KV's changes, the slots' invariant, the remote library's slot map, the writer machines' addresses
(at the cache workload's store `cacheR γkm`) and budgets (`nops · readTries` each), and every call slot's token and
pool ticket: the history `hs`, of `2w · nops` operations of clients below `2w`, linearizable against txnlin's model
at some table `L` of its operations' values (`linkvtxnS L`, txnwork's family `txnFam`; porcupine's checkable
`HistOk`), each operation's `ioOk` at it, its input `CacheIn` (`cacheInOk`'s pure part), and its result `cacheQ`
(its slot used by its model input, the pool's receipt, and a writer's successful Put's fact `okFactKM`).

**The pure premises**: the cache's prefix covers txnwork's keys, `errors.As` can take `*rpctypes.EtcdError`
(`cacheGet`'s), the logic's receipt bound (`remote.Do`'s counter clock), and `History`'s bounds at `2w` clients
(its `wg.Add`s at the thread bound: the caller's level-`0` token, given back, and `2 * threadBound GF ≤ 2^31`),
and `2w` an `int` (watch.go:179's `2*w`, which overflows from `w = 2^62` on).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Base
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.CacheHistDefs
public import Proof.go_etcd_io.etcd.cache.v3.InvCache
public import Proof.github_com.anishathalye.porcupine.Defs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Net go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.cache.v3
open github_com.anishathalye.porcupine github_com.anishathalye.porcupine.Theory
open github_com.mit_pdos.etcd_grove.examples.lib.remote
open github_com.mit_pdos.etcd_grove.examples.lib.txnwork
open github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote EtcdGrove.etcd_txnlin

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
variable [cache_sem : go_etcd_io.etcd.cache.v3.Assumptions]

/-- See the file header. -/
abbrev cacheHistory.spec : Prop :=
  ∀ [π : NetProtoGS] [ρ : RemoteGS] (c : Loc) (cf : CacheFields) (γr : ReadyNames) (γd : DemuxNames)
    (cap : Nat) (nodes : GoSlice) (ns : List GoString) (nops : w64) (γkm : client.KMNames)
    (γ : PendHNames) (γp : RdNames) (N : Nat),
  (∀ k ∈ wksL, cf.pfx <+: k) →
  errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty →
  receiptBound GF ≤ 2 ^ 63 →
  2 * threadBound GF ≤ 2 ^ 31 → 2 * ns.length < 2 ^ 63 → 0 ≤ sint.Z nops →
  (2 * ns.length * sint.Z nops < 2 ^ 60 ∨ receiptBound GF ≤ 2 ^ 60) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client ∗
      levelTok 0 ∗ nodes ↦*□ ns ∗
      isCacheFields (EM := client.etcdModelOfKV γkm) c cf γr γd cap ∗
      rdCtx γp (cacheReader (EM := client.etcdModelOfKV γkm) cf) N
        (cacheSlots (2 * ns.length) (sint.nat nops)) ∗
      pendCtxH γkm γ ∗ pendLibH γ tSeq.init ∗ monoListLbOwn γkm.ch ([[]] : List (List mvcc.Change)) ∗
      slotsCtx γ (cacheSlots (2 * ns.length) (sint.nat nops)) ∗
      mapCtx (Gg := hG.goose_globalGS) (I := VIn cacheG) ∗
      ([∗list] a ∈ ns, remoteAddr (Gg := hG.goose_globalGS) (cacheR (GF := GF) γkm) a ∗
        budUnits (Gg := hG.goose_globalGS) a (sint.nat nops * readTries)) ∗
      [∗list] k ∈ cacheSlots (2 * ns.length) (sint.nat nops), slotTok γ k.1 k.2 ∗ rdTicket γp k }}
    (App (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.cacheHistory))
      (Val #c)) (Val #nodes)) (Val #nops))
  {{ (sl : GoSlice) (hs : List Operation), RET #sl; ∃ L : List (OpV × (InM × OutM)),
      sl ↦* hs ∗ ownSliceCap Operation sl (DFrac.own 1) ∗ opsIoOk (linkvtxnS (GF := GF) L) hs ∗ levelTok 0 ∗
      ([∗list] o ∈ hs, cacheQ γkm γ γp ns.length o.ClientId' o.Input' o.Output') ∗
      ⌜HistOk hs ∧ Linearizable (linkvtxnS (GF := GF) L).M (histOf hs) ∧
        (hs.length : Int) = 2 * ns.length * sint.Z nops ∧
        ∀ o ∈ hs, 0 ≤ sint.Z o.ClientId' ∧ sint.Z o.ClientId' < 2 * ns.length ∧
          CacheIn ns.length o.ClientId' o.Input'⌝ }}

end spec

end etcd_dist_client
end EtcdGrove
end Perennial
