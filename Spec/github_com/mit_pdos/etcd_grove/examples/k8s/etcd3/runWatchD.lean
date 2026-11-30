/- Lean-first (no Rocq counterpart).

`runWatch(s, in)` on the shared KV (k8s-dist K8-17, **the watch arm of `Serve`'s dist proof, taken as its
callee until K8-6**): a watcher's input (kind 5, one `Gen` may return, `GenInA`, floored at the seeded revision)
through the API server's store `s` commits lintest's update over the model with foreign revisions (`linUD`, the
store's invariant on the shared KV `kInvD` and the `/registry/` share) and returns an output `y` that the update's
continuation accepts boxed (`Φ #(boxOut y)`: the model's observation and the output's `ioOk`), with at most 200
events when the watch ran (`consume`'s `maxEvents`, through `watchEvents` and `runWatch`; k8s-dist K10-15), and every
revision it names below `2^61` (`OutRevsBelow`: its events' are at most the read's revision, K10-28). This is the
statement K8-6 (watches over the shared KV: a dist `clientWatchOk` over `Watch_dist`, `kOkD_obs`) proves; its
premises are `Serve.spec`'s (the store's watcher at the share's KV names, `storeWatchOk`, as `NewStoreOnly`'s
post gives it), so K8-6 may strengthen what it asks only by changing both. K10-38: the output's `Raw` has no error, and
its events fix `compacted`'s answer (`evsComp`: the Error events' `*metav1.Status` reasons).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Calls
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Contract
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.WRun
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.CallD

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace k8s_etcd3

open Iris Iris.BI k8s github_com.anishathalye.porcupine
open github_com.mit_pdos.etcd_grove.examples.k8s.etcd3 (Input Output Obj item mstore mcfg state)
open go_etcd_io.etcd.server.v3.etcdserver

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [reg : EtcdGrove.k8s.CompactorRegistry]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Assumptions]
variable [go_etcd_io.etcd.client.v3.Assumptions]

/-- See the file header. -/
abbrev runWatchD.spec : Prop :=
  ∀ [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
    [k8s_io.apiserver.pkg.storage.etcd3.Assumptions]
    (γ : KNames) (sp : Loc) (c : StoreCfg GF DObj) (g0 : HSt) (γk : KVNames) (γs γsh : GName)
    (okS : mvcc.Change → Prop) (σ₀ : KVState) (l0 : List (List mvcc.Change)) (x : Input)
    (Φ : val → IProp GF),
  c.S = driverSpec → c.pathPrefix = go!"/registry" → c.resourcePrefix = go!"/objs" →
  c.di = decoderI → c.vi = versionerI → threadBound GF ≤ 2 ^ 30 - 1 → c.K.live →
  (∀ sv ∈ c.K.kvs, sv = γk) → uint.nat g0.st.rv ≤ g0.hist.length →
  x.Kind' = W64 5 → GenInA x → FloorOk g0.st.rv x →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3 ∗
      isPkgInit (PROP := IProp GF) pkg_id.k8s_io.apiserver.pkg.storage.etcd3 ∗ k8s.isStore sp c ∗
      etcd_dist.kvPfxHP γk regP γs okS γsh σ₀ ∗ k8s_dist.kInvD γ c g0 γs γsh σ₀ ∗
      monoListLbOwn γsh l0 ∗ storeWatchOk sp c driverW γk ∗ watchListOn ∗ rangeStreamOff ∗
      cachedIn c x ∗ threadTok ∗ k8s_dist.linUD γ g0 (boxIn x) Φ }}
    (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.runWatch))
      (Val #(interface.mkOk (go.GoType.PointerType k8s_io.apiserver.pkg.storage.etcd3.store.ty)
        #sp))) (Val #x))
  {{ (y : Output) (o : Obj) (ok : Bool), RET (PairV (PairV #y #o) #ok);
      Φ #(boxOut y) ∗ ⌜y.WFailed' = false → ((decWEventsL y.WEvents').getD []).length ≤ 200⌝ ∗
        ⌜OutRevsBelow (2 ^ 61) x y⌝ ∗ threadTok ∗
        ⌜y.Raw'.Err' = GoInterface.nil⌝ ∗ ∃ b, evsComp y.Raw'.Events' b }}

end spec

end k8s_etcd3
end EtcdGrove
end Perennial
