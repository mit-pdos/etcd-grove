/- Lean-first (no Rocq counterpart).

`Serve(s, in)` (`export.go`) on an API server of the dist deployment (k8s-dist K8-17;
`examples/k8s/dist/store.go`'s `StoreNode` runs it as `remote.Serve`'s operation): one operation through the
API server's store `s`, logically atomic against the driver's model with foreign revisions (`kStateD γ g0 S`,
lintest's state over `pMF g0 decOp`, `StoreFire.lean`), the in-process `Apply.spec` without the cache (which
stays with the orchestrator, `Record`) and over the shared cluster:

  `{{ kInOk c g0.st.rv (boxIn x) ∗ threadTok }} <<{ ∀∀ S, kStateD γ g0 S }>> Serve(s, x) @@ drvED
     <<{ ∃∃ S' o, kStateD γ g0 S' ∗ ⌜(pMF g0 decOp).step S (boxIn x, o) = some S' ∧ ∃ cf, S' cf ∧ NoWrap cf⌝ }>>
     {{ y, RET #y; ⌜∀ s, step s (boxIn x, boxOut y) = step s (boxIn x, o)⌝ ∗ ioOk (boxIn x) (boxOut y) ∗
        ⌜x.Kind' = 5 → y.WFailed' = false → ((decWEventsL y.WEvents').getD []).length ≤ 200⌝ ∗
        ⌜x.Kind' ≠ 5 → y.WFailed' = false⌝ ∗
        ⌜OutRevsBelow (2 ^ 61) x y⌝ ∗ (∃ b, rawCompOk x y.Raw' b) ∗
        (⌜x.Kind' ≠ 5 ∧ y.Err' = 0 ∧ y.Name' ≠ []⌝ -∗ cachedObjOk c (objOfL y)) ∗ threadTok }}`

It returns an answer `y` the model cannot tell from the committed `o` (its `Raw`, the store's error, is
allocated after the linearization point, as `Apply`'s); the caller boxes it (`any(y)`). The committed
configuration leaves the model's revision room (`NoWrap`, from the store's relation `KRelH`), and a unary
answer with an object and a name is a cached object (`cachedObjOk`, the in-process `Apply`'s `ansOk`), which
the dist store's codec facts take (k8s-dist K10-14/K10-15); a watch that ran answers at most 200 events
(`runWatchD.spec`'s post, from `consume`'s `maxEvents`); every revision the answer names is below `2^61`
(`OutRevsBelow`, k8s-dist K10-28: the store's reads fire below the share's receipt bound, `kInvD`'s `σ₀.rev +
receiptBound GF ≤ 2^61`; a watch's events are at most its read's revision, `kIdealL_rv_le`). A unary answer is
never a failed watch's (`WFailed` false, k8s-dist K10-30: the client's `IsUnknown` answer to a unary call is then an
`EOther` error, whose model step is the unknown answer's). `compacted` answers some `b` on the answer's `Raw`, `true` only on a
read at an explicit old revision or a pinned one (`rawCompOk`, k8s-dist K10-41: a unary call's from `callD.spec`'s
`callCompP` and `errPtrVal`, a watch's from `runWatchD.spec`'s `evsComp`).

Premises (`Apply.spec`'s, the in-process invariant `kInv` replaced by the shared KV's): the store `s`
(`isStore sp c`) holds the driver's objects under the driver's prefixes, decoder and versioner; every member
of its client is the one cluster's KV `γk` (`StoreListCase.lean`'s header: the client's endpoints are the
cluster's, rotated), whose `/registry/` share (`kvPfxHP γk regP γs okS γsh σ₀`, persistent; it admits every change, `∀ ch, okS ch`, as the
deployment's `etcd_dist.pfxOk regP` does) and lower bound of
its changes (`monoListLbOwn γsh l0`) it holds; the store's invariant on the shared KV (`kInvD`, StoreInv.lean);
the thread bound, the goroutine's `threadTok`, the feature gates (`rangeStreamOff`, `watchListOn`) and the
store's watcher at `γk` (`storeWatchOk`, `NewStoreOnly`'s post); the seeded revision within the seeded
history. The mask `drvED` is `drvE` and the client's invariants (open around the store's firings).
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
abbrev Serve.spec : Prop :=
  ∀ [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
    [k8s_io.apiserver.pkg.storage.etcd3.Assumptions]
    (γ : KNames) (sp : Loc) (c : StoreCfg GF DObj) (g0 : HSt) (γk : KVNames) (γs γsh : GName)
    (okS : mvcc.Change → Prop) (σ₀ : KVState) (l0 : List (List mvcc.Change)),
  c.S = driverSpec → c.pathPrefix = go!"/registry" → c.resourcePrefix = go!"/objs" →
  c.di = decoderI → c.vi = versionerI →
  errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty → storageErrTyOk →
  threadBound GF ≤ 2 ^ 30 - 1 → c.K.live → (∀ ch, okS ch) → (∀ sv ∈ c.K.kvs, sv = γk) →
  uint.nat g0.st.rv ≤ g0.hist.length →
  ⊢ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3 -∗
    isPkgInit (PROP := IProp GF) pkg_id.k8s_io.apiserver.pkg.storage.etcd3 -∗
    k8s.isStore sp c -∗ etcd_dist.kvPfxHP γk regP γs okS γsh σ₀ -∗
    k8s_dist.kInvD γ c g0 γs γsh σ₀ -∗ monoListLbOwn γsh l0 -∗ rangeStreamOff -∗
    storeWatchOk sp c driverW γk -∗ watchListOn -∗
    iprop(∀ x : Input,
      {{ kInOk c g0.st.rv (boxIn x) ∗ threadTok }} <<{ ∀∀ S, k8s_dist.kStateD γ g0 S }>>
        (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Serve))
          (Val #(interface.mkOk (go.GoType.PointerType
            k8s_io.apiserver.pkg.storage.etcd3.store.ty) #sp))) (Val #x)) @@ k8s_dist.drvED
      <<{ ∃∃ S' o, k8s_dist.kStateD γ g0 S' ∗
          ⌜(k8s_dist.pMF g0 decOp).step S (boxIn x, o) = some S' ∧ ∃ cf, S' cf ∧ k8s_dist.NoWrap cf⌝ }>>
      {{ (y : Output), RET #y;
        ⌜∀ s, (k8s_dist.pMF g0 decOp).step s (boxIn x, boxOut y) =
          (k8s_dist.pMF g0 decOp).step s (boxIn x, o)⌝ ∗
        (k8setcd3S (GF := GF) g0).ioOk (boxIn x) (boxOut y) ∗
        ⌜x.Kind' = W64 5 → y.WFailed' = false → ((decWEventsL y.WEvents').getD []).length ≤ 200⌝ ∗
        ⌜x.Kind' ≠ W64 5 → y.WFailed' = false⌝ ∗ ⌜OutRevsBelow (2 ^ 61) x y⌝ ∗
        (∃ b, rawCompOk x y.Raw' b) ∗
        (⌜x.Kind' ≠ W64 5 ∧ y.Err' = W64 0 ∧ y.Name' ≠ []⌝ -∗ cachedObjOk c (objOfL y)) ∗ threadTok }})

end spec

end k8s_etcd3
end EtcdGrove
end Perennial
