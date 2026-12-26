/-
What a function that registers one handler on a `ServeMux` does to the mux (`HandleDebug`, `HandleVersion`, `HandleMetrics`). Lean-first (real start-up;
2026-12-26; until then `embed.registers`, `embed/ServeClientsLaws.lean`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.Base
public import Proof.net.http.Boundary

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **A mux gets one more pattern**, `pat`, with a handler that `ServeMux.Handle` accepts, from a call `f` that has `R`. It does not say that serving the
handler is safe, nor what it answers. -/
abbrev etcdhttp.registers (pat : GoString) (R : IProp GF) (mux : Loc) (f : Expr) : Prop :=
  ∀ regs : List (GoString × GoInterface), pat ∉ regs.map Prod.fst →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp ∗ R ∗ http.muxOwn mux regs }}
    f
  {{ RET #(); ∃ h : GoInterface, ⌜http.handlerRegOk h⌝ ∗ http.muxOwn mux (regs ++ [(pat, h)]) }}

end defs

end EtcdGrove
end Perennial
