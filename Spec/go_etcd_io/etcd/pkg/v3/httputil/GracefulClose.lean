/-
Draining and closing an HTTP response body (#102).
-/
module

public import Proof.net.http.Boundary
public import Code.go_etcd_io.etcd.pkg.v3.httputil

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- The timer can drain the body concurrently with the snapshot sender's
ReadAll. It needs safe reads with arbitrary bytes and the separate Close right. -/
abbrev httputil.GracefulClose.spec : Prop :=
  ∀ (resp : Loc) (st : w64) (rd : GoInterface) (Hd : List (GoString × GoString) → Prop),
  {{ isPkgInit (PROP := IProp GF) pkg_id.io ∗ http.respAt resp st rd Hd ∗
      http.respCloser rd ∗ http.respDrain rd }}
    (App (Val (@! go_etcd_io.etcd.pkg.v3.httputil.GracefulClose)) (Val #resp))
  {{ RET #(); True }}

end spec
end EtcdGrove
end Perennial
