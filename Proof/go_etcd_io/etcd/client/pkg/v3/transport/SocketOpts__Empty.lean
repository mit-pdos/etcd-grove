/-
Proof of `Spec/go_etcd_io/etcd/client/pkg/v3/transport/SocketOpts__Empty.lean`. Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.client.pkg.v3.transport.SocketOpts__Empty

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.client.pkg.v3

-- The proof only reads the options, at any fraction: without the store instances the load ones are found.
attribute [-instance] transport.SocketOpts.SocketOpts_access_store_ReuseAddress
  transport.SocketOpts.SocketOpts_access_store_ReusePort

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.pkg.v3.transport.Assumptions]

theorem transport.SocketOpts.Empty.wp_proof :
    transport.SocketOpts.Empty.spec (GF := GF) (hG := hG) := by
  intro p dq so
  wp_start as Hso
  wp_auto
  cases so.ReuseAddress'
  all_goals
    simp only [Bool.not_false, Bool.not_true, Bool.true_and, Bool.false_and]
    wp_auto
    iapply HΦ $$ Hso

end proof

end EtcdGrove
end Perennial
