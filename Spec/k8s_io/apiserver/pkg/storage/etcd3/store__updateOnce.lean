/-
`(*store).updateOnce(ctx, span, key, destination, origState, data, 0, v, false)`
(`k8s.io/apiserver/pkg/storage/etcd3/store.go`; phase 4 of `notes/k8s-etcd3-plan.md`). Lean-first
(no Rocq counterpart).

One attempt at writing `tryUpdate`'s result `o'` (`data`, its encoding) at the prepared key `key`,
as `deleteOnce` (D30l): the transformer's value for `data`, then `OptimisticPut(key, value,
origState.rev, GetOnFailure: true)` through the client with the caller's updates at the members
(`k8sAuRW`, D30n, the model's `update` as the write). `origState` is a state `s` from a read, from
an absent key's read with `ignoreNotFound` (the zero state, at mod revision `0`: the put creates
the key), or from the cached object (`stFrom`, stage 7b), on which the preconditions (`pre`)
passed and `tryUpdate` gave `o'`, and the store did not skip the write (`o'` and `s` are not
unchanged and canonical). Its outcomes:

- an error (the transformer's, or the client's: the update fired at most once);
- success: the write at `σ`, `destination` the result at the new revision (`respIs`);
- a conflict: a read at the state `σ` the transaction saw (`W` back), its values no longer than
  etcd's request limit (`Client.OptimisticPut.spec`'s), and the store's reading of the key there
  (`stAt`).

No TTL (D30d); `ignoreNotFound` `ign`, the conflict's reading of an absent key the zero state
with it.

The caller's updates are any persistent family `U` meeting `RWLaws` (k8s-dist K8-20: in process
`k8sAuRW`, `k8sAuRW_laws`; on the shared KV `k8s_dist.k8sAuRWD`).
-/
module

public import Proof.k8s_io.apiserver.pkg.storage.etcd3.Steps
public import Proof.k8s_io.apiserver.pkg.storage.etcd3.RWLaws

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace k8s

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [reg : EtcdGrove.k8s.CompactorRegistry]
variable [package_sem : k8s_io.apiserver.pkg.storage.etcd3.Assumptions]

/-- See the file header. -/
abbrev store.updateOnce.spec : Prop :=
  ∀ [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
    (Obj : Type) [DecidableEq Obj] (E : Type) [KUserErr E] (sp : Loc) (c : StoreCfg GF Obj) (ci : GoInterfaceOk)
    (cd : context.ContextDesc (IProp GF)) (span : Loc) (key : GoString) (dest : GoInterface)
    (o0 : Obj) (rv0 : GoString) (st : Loc) (s : OState Obj) (x : GoInterface) (dsl : GoSlice)
    (v : _root_.Perennial.reflect.Value) (p : Loc) (ign : Bool)
    (pre : KPreF Obj) (f : Obj → Nat → Except E Obj) (o' : Obj) (W : IProp GF)
    (Φ : KVState → IProp GF) (U : KVNames → IProp GF) [∀ γv, Persistent (U γv)],
  c.pfx <+: key → key.length ≤ opKeyMax →
  RWLaws c key (updStep key ign c.S.zero pre f) W Φ U →
  pre s.o (uint.nat s.rev) = true →
  f s.o (uint.nat s.rev) = .ok o' → c.S.storedSizeOk o' →
  (!s.stale && decide (c.S.encode o' = s.data)) = false →
  {{ isPkgInit (PROP := IProp GF) pkg_id.k8s_io.apiserver.pkg.storage.etcd3 ∗ levelTok 0 ∗ (isStore sp c ∗
      ctxOk ci cd ∗ ctxErrClient ci cd ∗ ⌜span ≠ null⌝ ∗ ownStateX c st s x ∗ stFrom c key s ∗
      ⌜s.rev = W64 0 → ign = true⌝ ∗
      dsl ↦*□ c.S.encode o' ∗ c.S.objAt dest o0 rv0 ∗ ⌜reflectM.reflElem v c.S.objTy p⌝ ∗ W ∗
      ([∗list] γv ∈ c.K.kvs, U γv)) }}
    (App (App (App (App (App (App (App (App (App (Val (sp @!! go.GoType.PointerType
      k8s_io.apiserver.pkg.storage.etcd3.store.ty @!! go!"updateOnce")) (Val #(GoInterface.ok ci)))
      (Val #span)) (Val #key)) (Val #dest)) (Val #st)) (Val #dsl)) (Val #(W64 0))) (Val #v))
      (Val #ign))
  {{ (st' : Loc) (ok : Bool) (err : GoInterface), RET (PairV (PairV #st' #ok) #err); levelTok 0 ∗ ((unkErr c err ∗ ∃ o rv, c.S.objAt dest o rv) ∨
      (⌜ok = true ∧ err = GoInterface.nil⌝ ∗ ∃ σ, Φ σ ∗
        respIs c ((c.abs σ).update key ign c.S.zero pre f).2 err dest) ∨
      (⌜ok = false⌝ ∗ c.S.objAt dest o0 rv0 ∗ ∃ σ, rdFacts c σ ∗
        ⌜∀ v ∈ σ.kvs, v.value.length ≤ etcdKeyMax⌝ ∗ stAt c key ign σ st' err ∗
        (if stepHand c (updStep key ign c.S.zero pre f) σ then Φ σ else W))) }}

end spec

end k8s
end EtcdGrove
end Perennial
