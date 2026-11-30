/- Lean-first (no Rocq counterpart).

`call(s, in)` on the shared KV (k8s-dist K8-17): `call.spec` with the write updates of the shared cluster
(`callPreD`, `Proof/.../k8s/dist/CallD.lean`: `k8sAu1D`, `k8sAuRWD`, the client's update of etcd at the store's
transaction, for every transaction the share `okS` takes) in place of the in-process ones (`k8sAu1`, `k8sAuRW`,
whose atomic precondition hands the store `kvWf`/`kvSeen` at etcd's state, which only the store's catch-up
gives on the shared KV). A `Get`'s and a list's updates are `call.spec`'s. An instance of `call`'s one spec,
`call.specG` (K8-59: `callD.wp_proof`, `Proof/.../etcd3/callD.lean`); `Serve`'s dist proof takes it as its callee. The share admits every
change (`∀ ch, okS ch`, K8-19): `OpOkD` asks it of each transaction the store fires, and the deployment's
`/registry/` share has `okS = etcd_dist.pfxOk regP`, which holds of every change.
K10-38: the post also fixes `compacted`'s answer on the output with its provenance (`callCompP`), from
`call.specG`'s `callCompOk`, whose list-at-revision-0 disjunct the premise `QL R σ ⊢ ⌜σ.rev < 2 ^ 63⌝` excludes;
K10-41: and `call.specG`'s `errPtrVal` of the `Raw`'s error and its `nil` events.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Calls
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Contract
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.RawOk
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.InvP
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.CallD

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace k8s_etcd3

open Iris Iris.BI k8s
open github_com.mit_pdos.etcd_grove.examples.k8s.etcd3 (Input Output Obj item mstore mcfg state)
open go_etcd_io.etcd.server.v3.etcdserver

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [reg : EtcdGrove.k8s.CompactorRegistry]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Assumptions]

/-- See the file header. -/
abbrev callD.spec : Prop :=
  ∀ [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
    [k8s_io.apiserver.pkg.storage.etcd3.Assumptions]
    (sp : Loc) (c : StoreCfg GF DObj) (eD eU : GoInterface) (x : Input) (W : IProp GF)
    [Timeless W] (Φ : KVState → IProp GF) (Q : w64 → w64 → KVState → IProp GF)
    (QL : w64 → KVState → IProp GF) (PL : KVState → KVState → IProp GF) (okS : mvcc.Change → Prop),
  c.S = driverSpec → c.resourcePrefix = go!"/objs" → c.di = decoderI → c.vi = versionerI →
  errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty → storageErrTyOk →
  threadBound GF ≤ 2 ^ 30 - 1 → c.K.live → (∀ ch, okS ch) →
  prepareKeyM c.resourcePrefix (storeKeyL x.Key') false = some (storeKeyL x.Key') →
  c.pathPrefix ++ storeKeyL x.Key' = mkeyL x.Key' →
  InOk x → x.Val'.length ≤ 2 ^ 20 → CachedNoRV x →
  (∀ R m σ, Q R m σ ⊢ ⌜kvWf c σ⌝) →
  (∀ R σ, QL R σ ⊢ ⌜kvWf c σ ∧ kvWfHist c σ ∧ kvKeysShortP regP σ ∧ valsOkP σ⌝) →
  (∀ R σ σ', QL R σ ∗ PL σ σ' ⊢ ⌜kvSameHist σ σ' ∧ σ.rev ≤ σ'.rev⌝) →
  (∀ R σ, QL R σ ⊢ ⌜σ.rev < 2 ^ 63⌝) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3 ∗
      isPkgInit (PROP := IProp GF) pkg_id.k8s_io.apiserver.pkg.storage.etcd3 ∗ k8s.isStore sp c ∗
      globalAddr github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.errDeleteRejected ↦□ eD ∗
      globalAddr github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.errUpdateRejected ↦□ eU ∗
      cachedIn c x ∗ rangeStreamOff ∗ threadTok ∗
      (if x.Kind' = W64 4 then listPre c QL PL else k8s_dist.callPreD c okS eD eU x W Φ Q) }}
    (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.call))
      (Val #(interface.mkOk (go.GoType.PointerType k8s_io.apiserver.pkg.storage.etcd3.store.ty)
        #sp))) (Val #x))
  {{ (y : Output), RET #y; threadTok ∗
      (⌜plainOut y = otherL ∧ (x.Kind' ≠ W64 5 → y.Raw'.Events' = slice.nil)⌝ ∨
      ∃ σ : KVState, (if x.Kind' = W64 4 then
          iprop(∃ R : w64, □ QL R σ ∗ ⌜plainOut y = tooLargeL ∨ R = W64 (σ.rev : Int)⌝)
        else callAt x Φ Q σ) ∗
        ⌜plainOut y = callOut c eD eU x σ⌝ ∗ k8s_correctness.rawOk x y) ∗
      callCompP x y ∗ ⌜errPtrVal y.Raw'.Err' ∧ y.Raw'.Events' = slice.nil⌝ }}

end spec

end k8s_etcd3
end EtcdGrove
end Perennial
