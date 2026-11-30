/-
`(*store).conditionalDelete(ctx, key, out, v, preconditions, validateDeletion,
cachedExistingObject, false)`
(`k8s.io/apiserver/pkg/storage/etcd3/store.go`; phase 4 of `notes/k8s-etcd3-plan.md`). Lean-first
(no Rocq counterpart).

`Delete`'s loop on the prepared key `key`: read the key (`getCurrentState`), or start from the
cached object (`cachedOk`, `getStateFromObject`: not current), check the preconditions `pp`
(`preAt`, `Preconditions.Check`, when not `nil`) and `validateDeletion` (`validateOk`) on the
object, re-reading on a failure if the state was not current (`refreshOnError`), try the conditional delete (`deleteOnce`), and
retry on a conflict from the state the conflict saw. With the caller's updates at the members
(`k8sAuRW`, D30n: handing the caller's timeless token `W` at the linearization point), the outcome
is the model's `delete` (`delOut`): at the state the write fired at, or at a read whose state the
answer ("not found", a failed precondition, `validateDeletion`'s error) came from (the first read's through `rwInv`, a
conflict's directly), or an error of the client.

Decode errors not expected. (Preconditions and the cached object: stage 7b.)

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
abbrev store.conditionalDelete.spec : Prop :=
  ∀ [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
    (Obj : Type) [DecidableEq Obj] (E : Type) [KUserErr E] (sp : Loc) (c : StoreCfg GF Obj) (ci : GoInterfaceOk)
    (cd : context.ContextDesc (IProp GF)) (key : GoString) (out : GoInterface) (o0 : Obj)
    (rv0 : GoString) (v : _root_.Perennial.reflect.Value) (p : Loc) (pp : Loc) (pr : KPre)
    (cx : GoInterface) (ca : Option (Obj × w64))
    (validate : Obj → Nat → Option E) (vf : GoFunc) (W : IProp GF) [Timeless W]
    (Φ : KVState → IProp GF) (U : KVNames → IProp GF) [∀ γv, Persistent (U γv)],
  c.pfx <+: key → key.length ≤ opKeyMax →
  RWLaws c key (delStep key (c.S.preF pr) validate) W Φ U →
  {{ isPkgInit (PROP := IProp GF) pkg_id.k8s_io.apiserver.pkg.storage.etcd3 ∗ levelTok 0 ∗ (isStore sp c ∗
      ctxOk ci cd ∗ ctxErrClient ci cd ∗ c.S.objAt out o0 rv0 ∗
      ⌜reflectM.reflElem v c.S.objTy p⌝ ∗ preAt pp pr ∗ cachedOk c key cx ca ∗ W ∗
      ([∗list] γv ∈ c.K.kvs, U γv) ∗
      validateOk c validate vf) }}
    (App (App (App (App (App (App (App (App (Val (sp @!! go.GoType.PointerType
      k8s_io.apiserver.pkg.storage.etcd3.store.ty @!! go!"conditionalDelete"))
      (Val #(GoInterface.ok ci))) (Val #key)) (Val #out)) (Val #v)) (Val #pp)) (Val #vf))
      (Val #cx)) (Val #false))
  {{ (err : GoInterface), RET #err; levelTok 0 ∗ (delOut c key (c.S.preF pr) validate Φ err out) }}

end spec

end k8s
end EtcdGrove
end Perennial
