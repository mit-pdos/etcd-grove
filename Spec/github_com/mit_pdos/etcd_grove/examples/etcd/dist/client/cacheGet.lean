/- Lean-first (no Rocq counterpart). `cacheGet(c, key)` (`examples/etcd/dist/client/watch.go`, with the
prophecy patch `etc/proph-patches/putget-dist/01-cache-get-revision.patch`): the cache workload's read, a
default `Get` of `key` through the watch cache `c` (in a context with the request timeout), its output as
txnwork's range read's (`Output{Rev, Count, More, KVs}` of the reply), `Output{Err: true}` on an error.

This is the reader's half of `cacheHistory`'s `apply` closure, in the form perclient's `decApplySpecId`
unfolds to (remote's `Run.lean` passes the same form to `pend_choice`): lintest's update over txnwork's decoded
model (`▷ linAUH γ K`, `K` over the decodings `DH = InM × Ans OutM`, at the cache workload's pending-writes
invariant `pendCtxH`) is in the pre; the post has its continuation at the decoding the read committed, the
reader's model input `cacheRangeM key` with the answer of an output `ym` the returned Go output holds
(`outOwn y ym`): on an answer, the model's output at the state the read linearizes at; on an error, `errOutM`.
The reader's slot is used by its input (`slotTok γ cl j` in, `slotUsed γ cl j (cacheRangeM key)` out: the end of
the run counts the slots, as for the writers). The read linearizes when the KV reaches the revision the cache
answers at (a prophecy, resolved with the reply's header revision). The key is one of the workload's
(`key ∈ wksL`) and the cache's prefix covers it (`cf.pfx <+: key`). The call takes the level-`0` part of its
thread's token (`levelTok 0`, what the cache's `Get` takes) and one of the cache's store readers, both given
back: `cacheHistory`'s readers borrow the store reader from a pool with their level-`1` token
(`CacheRdPool.lean`). The boot's lower bound of the KV's changes (`[[]]`) says etcd has reached revision `1`.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Base
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.PendH
public import Proof.go_etcd_io.etcd.cache.v3.InvCache

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Net go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.cache.v3
open github_com.mit_pdos.etcd_grove.examples.lib.txnwork
open github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote EtcdGrove.etcd_txnlin
open github_com.mit_pdos.etcd_grove.examples.lib.remote

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
variable [cache_sem : go_etcd_io.etcd.cache.v3.Assumptions]

/-- See the file header. -/
abbrev cacheGet.spec : Prop :=
  ∀ (c : Loc) (cf : CacheFields) (γr : ReadyNames) (γd : DemuxNames) (cap : Nat)
    (γkm : client.KMNames) (γ : PendHNames) (L : List (Nat × Nat)) (cl j : Nat)
    (k : GoString) (K : DH → IProp GF),
  k ∈ wksL → cf.pfx <+: k →
  errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client ∗
      levelTok 0 ∗
      isCacheFields (EM := client.etcdModelOfKV γkm) c cf γr γd cap ∗
      cacheReader (EM := client.etcdModelOfKV γkm) cf ∗
      pendCtxH γkm γ ∗ monoListLbOwn γkm.ch ([[]] : List (List mvcc.Change)) ∗
      slotsCtx γ L ∗ slotTok γ cl j ∗
      ▷ linAUH γ K }}
    (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.cacheGet)) (Val #c))
      (Val #k))
  {{ (y : Output), RET #y; levelTok 0 ∗ cacheReader (EM := client.etcdModelOfKV γkm) cf ∗
      (∃ ym : OutM, K (cacheRangeM k, ansOf ym) ∗ outOwn y ym) ∗ slotUsed γ cl j (cacheRangeM k) }}

end spec

end etcd_dist_client
end EtcdGrove
end Perennial
