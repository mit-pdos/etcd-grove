/- Lean-first (no Rocq counterpart).

`call(s, in)` (k8s_etcd3.go) over any update families: **the one spec of `call`** (k8s-dist K8-59; the
`store.*G` specs are the precedent). `call.spec`'s statement with the caller's write updates at each member
abstract (`callPreG`: a `Create`'s `UC γv`, a `Delete`'s `UD γv`, a `GuaranteedUpdate`'s `UU γv`, the last two
persistent), given the laws the store's generic writes need of them (`store.CreateG.spec`'s law at the
driver's key and object; `RWLaws` at its delete and update steps). Its instances: `call.spec` (in process,
`k8sAu1`/`k8sAuRW`, laws `k8sAu1_kvAu1`, `k8sAuRW_laws`; `Proof/.../etcd3/call.lean`) and `callD.spec` (the
shared KV, `k8s_dist.k8sAu1D`/`k8sAuRWD`, laws `k8sAu1D_optPut`, `k8sAuRWD_laws`; `Proof/.../etcd3/callD.lean`).
A `Get`'s and a list's updates and the premises are `call.spec`'s; the post is `call.spec`'s and `callCompOk`
(`compacted`'s answer on the output's `Raw` error, with its provenance: K10-37), and (K10-41) the `Raw`'s error
is a pointer if it is a `*StorageError` (`errPtrVal`) and its events are `nil`.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Calls
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Contract
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.RawOk
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.InvP
public import Proof.k8s_io.apiserver.pkg.storage.etcd3.RWLaws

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
abbrev call.specG : Prop :=
  ∀ [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
    [k8s_io.apiserver.pkg.storage.etcd3.Assumptions]
    (sp : Loc) (c : StoreCfg GF DObj) (eD eU : GoInterface) (x : Input) (W : IProp GF)
    [Timeless W] (Φ : KVState → IProp GF) (Q : w64 → w64 → KVState → IProp GF)
    (QL : w64 → KVState → IProp GF) (PL : KVState → KVState → IProp GF)
    (UC UD UU : KVNames → IProp GF) [∀ γv, Persistent (UD γv)] [∀ γv, Persistent (UU γv)],
  c.S = driverSpec → c.resourcePrefix = go!"/objs" → c.di = decoderI → c.vi = versionerI →
  errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty → storageErrTyOk →
  threadBound GF ≤ 2 ^ 30 - 1 → c.K.live →
  prepareKeyM c.resourcePrefix (storeKeyL x.Key') false = some (storeKeyL x.Key') →
  c.pathPrefix ++ storeKeyL x.Key' = mkeyL x.Key' →
  InOk x → x.Val'.length ≤ 2 ^ 20 → CachedNoRV x →
  (∀ R m σ, Q R m σ ⊢ ⌜kvWf c σ⌝) →
  (∀ R σ, QL R σ ⊢ ⌜kvWf c σ ∧ kvWfHist c σ ∧ kvKeysShortP regP σ ∧ valsOkP σ⌝) →
  (∀ R σ σ', QL R σ ∗ PL σ σ' ⊢ ⌜kvSameHist σ σ' ∧ σ.rev ≤ σ'.rev⌝) →
  (∀ (v : GoString) (γv : KVNames), γv ∈ c.K.kvs → c.S.dec v = some (mkObj x, true) →
    UC γv ⊢ kvOpAu1 γv (.txn (kubernetes.optPutTxn (mkeyL x.Key') v (W64 0) false))
      (fun σ => iprop(Φ σ ∗ rdFacts c σ))) →
  RWLaws c (mkeyL x.Key') (delStep (mkeyL x.Key') (preD x) (rejD eD x.HasReject' x.Reject')) W Φ UD →
  RWLaws c (mkeyL x.Key') (updStep (mkeyL x.Key') x.IgnoreNotFound' dzero (preD x) (updD eU x)) W Φ UU →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3 ∗
      isPkgInit (PROP := IProp GF) pkg_id.k8s_io.apiserver.pkg.storage.etcd3 ∗ k8s.isStore sp c ∗
      globalAddr github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.errDeleteRejected ↦□ eD ∗
      globalAddr github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.errUpdateRejected ↦□ eU ∗
      cachedIn c x ∗ rangeStreamOff ∗ threadTok ∗
      (if x.Kind' = W64 4 then listPre c QL PL else callPreG c x W Q UC UD UU) }}
    (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.call))
      (Val #(interface.mkOk (go.GoType.PointerType k8s_io.apiserver.pkg.storage.etcd3.store.ty)
        #sp))) (Val #x))
  {{ (y : Output), RET #y; threadTok ∗
      (⌜plainOut y = otherL ∧ (x.Kind' ≠ W64 5 → y.Raw'.Events' = slice.nil)⌝ ∨
      ∃ σ : KVState, (if x.Kind' = W64 4 then
          iprop(∃ R : w64, □ QL R σ ∗ ⌜plainOut y = tooLargeL ∨ R = W64 (σ.rev : Int)⌝)
        else callAt x Φ Q σ) ∗
        ⌜plainOut y = callOut c eD eU x σ⌝ ∗ k8s_correctness.rawOk x y) ∗ callCompOk x QL y ∗
      ⌜errPtrVal y.Raw'.Err' ∧ y.Raw'.Events' = slice.nil⌝ }}

end spec

end k8s_etcd3
end EtcdGrove
end Perennial
