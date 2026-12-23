/- A single choice of the client's interface fields suffices for the Lock
and Election contracts, even though each prefix has its own specifications. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3lock.Defs

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.v3lock

open Iris Iris.BI Iris.ProofMode concurrency

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [HeapGS HasLC.hasLC GF] [EtcdModel GF] [go.Semantics]

/-- Every prefix uses the same KV and Watcher interface values. The session and
mutex share one context and the session uses this client's logger and Lease. -/
theorem lockClientOk_fields (c : Loc) :
    lockClientOk (GF := GF) c ⊣⊢
      ∃ (kv w ctx lease : GoInterfaceOk) (cs : context.ContextDesc (IProp GF)),
        clientKVAddr c ↦□ GoInterface.ok kv ∗ clientWatcherAddr c ↦□ GoInterface.ok w ∗
        structFieldRef go_etcd_io.etcd.client.v3.Client go!"ctx" c ↦□ GoInterface.ok ctx ∗
        structFieldRef go_etcd_io.etcd.client.v3.Client go!"Lease" c ↦□ GoInterface.ok lease ∗
        isClientLogger c ∗ context.isContext ctx cs ∗ metadata.outgoingCtxOkC ctx ∗
        isEtcdLease lease ∗ □ ∀ pfx : GoString,
          isEtcdKV kv pfx ∗ isEtcdTxnKV kv pfx ∗ isEtcdDeleteKV kv pfx ∗ isEtcdRangeWatcher w pfx := by
  unfold lockClientOk isEtcdSessionClient isEtcdLeaseClient isEtcdMutexClient
  constructor
  · iintro ⟨%_, ⟨-, ⟨%lease, #Hlease, #HL⟩, #Hlg⟩, #Hmutex⟩
    ihave ⟨%kv, %w, %ctx, %cs, #Hkv, #Hw, #Hctx, #Hcs, #Hmd, -⟩ := Hmutex $$ %([])
    iexists kv, w, ctx, lease, cs
    iframe Hkv Hw Hctx Hlease Hlg Hcs Hmd HL
    iintro !> %pfx
    ihave ⟨%kv', %w', %_, %_, #Hkv', #Hw', -, -, -, #Hops⟩ := Hmutex $$ %pfx
    icombine Hkv Hkv' gives %hk
    icombine Hw Hw' gives %hw
    cases hk
    cases hw
    iexact Hops
  · iintro ⟨%kv, %w, %ctx, %lease, %cs, #Hkv, #Hw, #Hctx, #Hlease, #Hlg, #Hcs, #Hmd, #HL, #Hops⟩
    iexists GoInterface.ok ctx
    isplitl []
    · iframe Hctx Hlg
      iexists lease
      iframe Hlease HL
    iintro !> %pfx
    iexists kv, w, ctx, cs
    iframe Hkv Hw Hctx Hcs Hmd
    iapply Hops $$ %pfx

end Perennial.EtcdGrove.v3lock
end
