/- Lean-first (no Rocq counterpart). `cacheGet(c, key)` (`examples/etcd/dist/client/watch.go`, with the
prophecy patch `etc/proph-patches/putget-dist/01-cache-get-revision.patch`): the cache workload's read, a
default `Get` of `key` through the watch cache `c` (in a context with the request timeout), its output as
txnwork's get's, `Output{Err: true}` on an error.

This is the reader's half of `cacheHistory`'s `apply` closure, in the form perclient's `applySpecId`
unfolds to (remote's `Run.lean` passes the same form to `pend_choice`): lintest's update for the reader's
Get input `x` of `key` (`▷ linAUH γkm γ x K`, at the cache workload's pending-writes invariant `pendCtxH`)
is in the pre, and its continuation at the returned output (`K (boxOut y)`) is in the post, with the
model's `ioOk` (the boxing fact, for a Get) and the reader's slot, used by `x` (`slotTok γ cl j` in,
`slotUsed γ cl j x` out: the end of the run counts the slots, as for the writers). The read linearizes when
the KV reaches the revision the cache answers at (a prophecy, resolved with the reply's header revision).
The cache's prefix must cover the key (`cf.pfx <+: key`). The call takes the level-`0` part of its thread's
token (`levelTok 0`, what the cache's `Get` takes) and one of the cache's store readers, both given back:
`cacheHistory`'s readers borrow the store reader from a pool with their level-`1` token
(`CacheRdPool.lean`). The boot's lower bound of the KV's changes
(`[[]]`) says etcd has reached revision `1`.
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
    (x : VIn kvAll) (k : GoString) (K : GoInterface → IProp GF),
  decIn x.1 = some (.get k) → cf.pfx <+: k →
  errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client ∗
      levelTok 0 ∗
      isCacheFields (EM := client.etcdModelOfKV γkm) c cf γr γd cap ∗
      cacheReader (EM := client.etcdModelOfKV γkm) cf ∗
      pendCtxH γkm γ ∗ monoListLbOwn γkm.ch ([[]] : List (List mvcc.Change)) ∗
      slotsCtx γ L ∗ slotTok γ cl j ∗
      ▷ linAUH γkm γ x.1 K }}
    (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.cacheGet)) (Val #c))
      (Val #k))
  {{ (y : Output), RET #y; levelTok 0 ∗ cacheReader (EM := client.etcdModelOfKV γkm) cf ∗
      K (boxOut y) ∗ (cacheS γkm).ioOk (boxIn x.1) (boxOut y) ∗ slotUsed γ cl j x.1 }}

end spec

end etcd_dist_client
end EtcdGrove
end Perennial
