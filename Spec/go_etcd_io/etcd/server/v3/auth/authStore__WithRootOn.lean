/-
`WithRoot` with the simple provider: the lease expiry's revocations and the health endpoints' reads.
-/
module
public import Proof.go_etcd_io.etcd.server.v3.auth.RootContext
public import Proof.go_etcd_io.etcd.server.v3.auth.RootSource
public import Proof.go_etcd_io.etcd.server.v3.auth.TokenSimple

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section

namespace Perennial
namespace EtcdGrove
namespace auth
open Iris Iris.BI go_etcd_io.etcd.server.v3.auth

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.auth.Assumptions]

def rootStore (st : Loc) (γa : AuthNames) : IProp GF :=
  iprop((∃ R : IProp GF, authInv st R (.on γa)) ∗ ∃ p : Loc, ⌜p ≠ null⌝ ∗
    aF go!"tokenProvider" st ↦□
      interface.mkOk (go.GoType.PointerType tokenSimple.ty) #p ∗
    simpleOk p γa.tok γa.fresh)

instance (st : Loc) (γa : AuthNames) : Persistent (rootStore (GF := GF) st γa) := by
  unfold rootStore; infer_instance

/-- On any context. On disabled authentication or a prefix error it returns
the same context. Otherwise the new context carries the internal token, with
index zero, and has every other value of the old one (`rootChild`). Its
cancellation is the old one's. Nothing says that the token stays valid. -/
abbrev authStore.WithRoot.specOn : Prop :=
  ∀ (st : Loc) (γa : AuthNames) (RD : IProp GF) (ctx : GoInterfaceOk)
      (cd : context.ContextDesc (IProp GF)),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ∗ RD ∗
      rootStore st γa ∗ rootSource γa.tok ∗ context.isContext ctx cd ∗
      □ ({{ RD }} (App (Val (st @!! go.GoType.PointerType authStore.ty @!! go!"IsAuthEnabled"))
          (Val #()))
        {{ (b : Bool), RET #b; RD ∗ enabledVerdict (.on γa) b }}) }}
    (App (Val (st @!! go.GoType.PointerType authStore.ty @!! go!"WithRoot"))
      (Val #(GoInterface.ok ctx)))
  {{ (ctx' : GoInterfaceOk), RET #(GoInterface.ok ctx');
      RD ∗ context.isContext ctx' cd ∗
        (⌜ctx' = ctx⌝ ∨ ∃ pre, ⌜tokPrefixOk pre⌝ ∗ rootChild ctx ctx' (simpleTok pre (W64 0))) }}

end auth
end EtcdGrove
end Perennial
