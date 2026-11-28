/-
`(*store).Create(ctx, key, obj, out, 0)` over any update family (k8s-dist K8-18b): `store.Create.spec` with the
caller's update at each member an abstract `U γv`, given the law the store needs of it: for every encoding `v`
of the object, `U γv` gives the client's one-shot update of etcd at the store's transaction (`optPutTxn` of the
key and `v`, no lease), answering the caller's `Φ σ` and the store's facts at `σ` (`kvWf`, room for two
revisions, `kvSeen`). In process `U` is `k8sAu1` and the law is `k8sAu1_kvAu1` (`store.Create.wp_proof`); on
the shared KV it is `k8s_dist.k8sAu1D` (`Proof/.../k8s/dist/CallD.lean`). Lean-first (no Rocq counterpart).
-/
module

public import Proof.k8s_io.apiserver.pkg.storage.etcd3.Updates
public import Proof.k8s_io.apiserver.pkg.storage.Defs
public import Proof.k8s_io.apiserver.pkg.audit.CtxKeys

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
abbrev store.CreateG.spec : Prop :=
  ∀ [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
    (Obj : Type) [DecidableEq Obj] (sp : Loc) (c : StoreCfg GF Obj) (ci : GoInterfaceOk)
    (cd : context.ContextDesc (IProp GF)) (key : GoString) (obj : GoInterface) (o : Obj)
    (rv : GoString) (out : GoInterface) (o0 : Obj) (rv0 : GoString) (k : GoString)
    (Φ : KVState → IProp GF) (U : KVNames → IProp GF),
  prepareKeyM c.resourcePrefix key false = some k →
  (c.pathPrefix ++ k).length ≤ opKeyMax →
  c.S.storedSizeOk o →
  c.S.parseRV rv = some (W64 0) →
  (∀ (v : GoString) (γv : KVNames), γv ∈ c.K.kvs → c.S.dec v = some (o, true) →
    U γv ⊢ kvOpAu1 γv (.txn (kubernetes.optPutTxn (c.pathPrefix ++ k) v (W64 0) false))
      (fun σ => iprop(Φ σ ∗ ⌜kvWf c σ ∧ σ.rev + 2 < 2 ^ 63⌝ ∗ kvSeen c.γh σ))) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.k8s_io.apiserver.pkg.storage.etcd3 ∗ levelTok 0 ∗ (isStore sp c ∗
      ctxOk ci cd ∗ ctxErrClient ci cd ∗ k8sctx.k8sCtxOk ci ∗ c.S.objAt obj o rv ∗ c.S.objAt out o0 rv0 ∗
      ([∧list] γv ∈ c.K.kvs, U γv)) }}
    (App (App (App (App (App (Val (sp @!! go.GoType.PointerType
      k8s_io.apiserver.pkg.storage.etcd3.store.ty @!! go!"Create")) (Val #(GoInterface.ok ci)))
      (Val #key)) (Val #obj)) (Val #out)) (Val #(W64 0)))
  {{ (err : GoInterface), RET #err; levelTok 0 ∗ ((∃ o' rv', c.S.objAt obj o' rv') ∗
      ((unkErr c err ∗ ∃ o' rv', c.S.objAt out o' rv') ∨
        (∃ σ : KVState, Φ σ ∗
          respIs (E := Empty) c ((c.abs σ).create (c.pathPrefix ++ k) o 0).2 err out))) }}

end spec

end k8s
end EtcdGrove
end Perennial
