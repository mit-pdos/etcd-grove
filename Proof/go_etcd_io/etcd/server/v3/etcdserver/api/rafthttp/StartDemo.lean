/-
Prototype (2026-12-24, notes/real-startup-plan.md, finding 7): a `main` that sets rafthttp's timeouts, as
`embed.StartEtcd`'s caller does, and then uses a function that reads them.
-/
module

public import Proof.runtime.StartCell
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.newStreamRoundTripper

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open _root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.api

section demo
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- `ConnReadTimeout = 5s; ConnWriteTimeout = 5s; newStreamRoundTripper(tls, dt)` -/
theorem startDemo (hN : rafthttp.newStreamRoundTripper.spec (GF := GF) (hG := hG))
    (g : GoString → IProp GF) (σ0 : GMap GoString Bool)
    (tls : go_etcd_io.etcd.client.pkg.v3.transport.TLSInfo) (dt : w64) (Htls : transport.tlsEmpty tls) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp ∗ ownInitLb g σ0 }}
      (Seq (App (Val (GoInstruction (GoStore go.int64)))
        (Val (PairV #(globalAddr rafthttp.ConnReadTimeout) #(W64 5000000000))))
      (Seq (App (Val (GoInstruction (GoStore go.int64)))
        (Val (PairV #(globalAddr rafthttp.ConnWriteTimeout) #(W64 5000000000))))
      (App (App (Val (@! rafthttp.newStreamRoundTripper)) (Val #tls)) (Val #dt))))
    {{ (rt err : GoInterface), RET (PairV #rt #err); True }} := by
  wp_start_folded as Hown
  ihave Hri : (rafthttp.rafthttpInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hri with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, #HCRT, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, #HCWT, -⟩
  wp_apply (wp_startCell_store (V := w64) (t := go.int64) _ _ g σ0) $$ [$HCRT $Hown] as Hown
  wp_pures
  wp_apply (wp_startCell_store (V := w64) (t := go.int64) _ _ g σ0) $$ [$HCWT $Hown] as Hown
  wp_pures
  imod (startOver_intro ⊤ g σ0) $$ Hown with #Hover
  wp_apply (hN tls dt Htls) $$ [$Hpkg $Hover] as %rt %err -
  iapply HΦ
  itrivial

end demo

end EtcdGrove
end Perennial
