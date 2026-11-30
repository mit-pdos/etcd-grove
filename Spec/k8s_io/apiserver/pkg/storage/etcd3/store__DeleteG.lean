/-
`store.Delete.spec` over any update family (k8s-dist K8-20), as `store.CreateG.spec`: the caller's updates
at the members an abstract persistent `U γv`, given the laws the store needs of them (`RWLaws`,
`Proof/.../etcd3/RWLaws.lean`: the read, and the conditional transaction at the key). In process `U` is
`k8sAuRW` (`k8sAuRW_laws`, `store.Delete.wp_proof`); on the shared KV it is `k8s_dist.k8sAuRWD`.
Otherwise as `store.Delete.spec` (`Spec/.../etcd3/store__Delete.lean`, whose header describes it). Lean-first (no
Rocq counterpart).
-/
module

public import Proof.k8s_io.apiserver.pkg.storage.etcd3.Steps
public import Proof.k8s_io.apiserver.pkg.storage.etcd3.RWLaws
public import Proof.k8s_io.apiserver.pkg.storage.Defs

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
abbrev store.DeleteG.spec : Prop :=
  ∀ [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
    (Obj : Type) [DecidableEq Obj] (E : Type) [KUserErr E] (sp : Loc) (c : StoreCfg GF Obj) (ci : GoInterfaceOk)
    (cd : context.ContextDesc (IProp GF)) (key : GoString) (out : GoInterface) (o0 : Obj)
    (rv0 : GoString) (pp : Loc) (pr : KPre) (cx : GoInterface) (ca : Option (Obj × w64))
    (opts : k8s_io.apiserver.pkg.storage.DeleteOptions)
    (validate : Obj → Nat → Option E) (vf : GoFunc) (W : IProp GF) [Timeless W]
    (Φ : KVState → IProp GF) (k : GoString) (U : KVNames → IProp GF) [∀ γv, Persistent (U γv)],
  RWLaws c (c.pathPrefix ++ k) (delStep (c.pathPrefix ++ k) (c.S.preF pr) validate) W Φ U →
  {{ isPkgInit (PROP := IProp GF) pkg_id.k8s_io.apiserver.pkg.storage.etcd3 ∗ levelTok 0 ∗ (isStore sp c ∗
      ⌜prepareKeyM c.resourcePrefix key false = some k ∧ (c.pathPrefix ++ k).length ≤ opKeyMax ∧
        opts.ExpectTransformOrDecodeError' = false⌝ ∗
      ctxOk ci cd ∗ ctxErrClient ci cd ∗ c.S.objAt out o0 rv0 ∗ preAt pp pr ∗
      cachedOk c (c.pathPrefix ++ k) cx ca ∗ W ∗
      ([∗list] γv ∈ c.K.kvs, U γv) ∗
      validateOk c validate vf) }}
    (App (App (App (App (App (App (App (Val (sp @!! go.GoType.PointerType
      k8s_io.apiserver.pkg.storage.etcd3.store.ty @!! go!"Delete")) (Val #(GoInterface.ok ci)))
      (Val #key)) (Val #out)) (Val #pp)) (Val #vf)) (Val #cx)) (Val #opts))
  {{ (err : GoInterface), RET #err; levelTok 0 ∗ (delOut c (c.pathPrefix ++ k) (c.S.preF pr) validate Φ err out) }}

end spec

end k8s
end EtcdGrove
end Perennial
