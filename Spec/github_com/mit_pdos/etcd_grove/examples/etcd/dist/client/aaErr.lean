/-
`aaErr(f)` (`examples/etcd/dist/client/authadmin.go`): one request through `f` in a context with the request
timeout (no outgoing metadata), cancelled after it; `f`'s error returned. `f` is called once, with the caller's `R` and the context
(`ctxOk`, `ctxErrClient`, no outgoing metadata), and its contract `Φ` of the error it returns is the caller's.
Lean-first (no Rocq counterpart).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Base
public import Proof.go_etcd_io.etcd.client.v3.TimeoutCtx

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Net client
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]

/-- See the file header. -/
abbrev aaErr.spec : Prop :=
  ∀ [_root_.Perennial.errors.Assumptions] [_root_.Perennial.fmt.Assumptions]
    [go_etcd_io.etcd.api.v3.v3rpc.rpctypes.Assumptions]
    (f : GoFunc) (R : IProp GF) (Φ : GoInterface → IProp GF),
  errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client ∗
      levelTok 0 ∗ R ∗
      □ (∀ (ctx : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)),
        {{ levelTok 0 ∗ R ∗ ctxOk ctx cd ∗ ctxErrClient ctx cd ∗ metadata.outMD ctx none }}
          (App (Val #f) (Val #(interface.ok ctx)))
        {{ (err : GoInterface), RET #err; levelTok 0 ∗ Φ err }}) }}
    (App (Val (@! client.aaErr)) (Val #f))
  {{ (err : GoInterface), RET #err; levelTok 0 ∗ Φ err }}

end spec

end etcd_dist_client
end EtcdGrove
end Perennial
