/-
`store.GuaranteedUpdate.spec` over any update family (k8s-dist K8-20), as `store.CreateG.spec`: the caller's updates
at the members an abstract persistent `U γv`, given the laws the store needs of them (`RWLaws`,
`Proof/.../etcd3/RWLaws.lean`: the read, and the conditional transaction at the key). In process `U` is
`k8sAuRW` (`k8sAuRW_laws`, `store.GuaranteedUpdate.wp_proof`); on the shared KV it is `k8s_dist.k8sAuRWD`.
Otherwise as `store.GuaranteedUpdate.spec` (`Spec/.../etcd3/store__GuaranteedUpdate.lean`, whose header describes it). Lean-first (no
Rocq counterpart).
-/
module

public import Proof.k8s_io.apiserver.pkg.storage.etcd3.Steps
public import Proof.k8s_io.apiserver.pkg.storage.etcd3.RWLaws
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
abbrev store.GuaranteedUpdateG.spec : Prop :=
  ∀ [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
    (Obj : Type) [DecidableEq Obj] (E : Type) [KUserErr E] (sp : Loc) (c : StoreCfg GF Obj) (ci : GoInterfaceOk)
    (cd : context.ContextDesc (IProp GF)) (key : GoString) (dest : GoInterface) (o0 : Obj)
    (rv0 : GoString) (ign : Bool) (pp : Loc) (pr : KPre) (cx : GoInterface)
    (ca : Option (Obj × w64)) (f : Obj → Nat → Except E Obj) (uf : GoFunc) (W : IProp GF)
    [Timeless W] (Φ : KVState → IProp GF) (k : GoString) (U : KVNames → IProp GF) [∀ γv, Persistent (U γv)],
  RWLaws c (c.pathPrefix ++ k) (updStep (c.pathPrefix ++ k) ign c.S.zero (c.S.preF pr) f) W Φ U →
  {{ isPkgInit (PROP := IProp GF) pkg_id.k8s_io.apiserver.pkg.storage.etcd3 ∗ levelTok 0 ∗ (isStore sp c ∗
      ⌜prepareKeyM c.resourcePrefix key false = some k ∧ (c.pathPrefix ++ k).length ≤ opKeyMax ∧
        -- the size premise: a result the store writes fits (see the file header)
        (∀ (v d : GoString) (stl : Bool) (o : Obj) (n : Nat) (o' : Obj), v.length ≤ etcdKeyMax →
          c.S.fromS v = some (d, stl) → c.S.decode d = some o → f o n = .ok o' →
          (stl = true ∨ c.S.encode o' ≠ d) → c.S.storedSizeOk o') ∧
        (ign = true → ∀ o', f c.S.zero 0 = .ok o' → c.S.storedSizeOk o') ∧
        (∀ o r o', ca = some (o, r) → f o (uint.nat r) = .ok o' → c.S.encode o' ≠ c.S.encode o →
          c.S.storedSizeOk o') ∧
        -- the cached object's scope premise (D1; `issues/k8s-etcd3-cached-noop-skips-preconditions.md`)
        (∀ o r, ca = some (o, r) → pr.rv = none ∧ ∀ n, f o n = f o (uint.nat r))⌝ ∗
      ctxOk ci cd ∗ ctxErrClient ci cd ∗ k8sctx.k8sCtxOk ci ∗ audit.auditOff ci ∗ c.S.objAt dest o0 rv0 ∗ preAt pp pr ∗
      cachedOk c (c.pathPrefix ++ k) cx ca ∗ W ∗
      ([∗list] γv ∈ c.K.kvs, U γv) ∗
      tryUpdateOk c f uf) }}
    (App (App (App (App (App (App (App (Val (sp @!! go.GoType.PointerType
      k8s_io.apiserver.pkg.storage.etcd3.store.ty @!! go!"GuaranteedUpdate"))
      (Val #(GoInterface.ok ci))) (Val #key)) (Val #dest)) (Val #ign)) (Val #pp)) (Val #uf))
      (Val #cx))
  {{ (err : GoInterface), RET #err; levelTok 0 ∗ (updOut c (c.pathPrefix ++ k) ign c.S.zero (c.S.preF pr) f Φ err dest) }}

end spec

end k8s
end EtcdGrove
end Perennial
