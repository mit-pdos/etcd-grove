/-
Lean-first (no Rocq counterpart).

The proof of `opsOf`: its loop (`opsOf_loop`), with `opOf`'s spec.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.OpsOfLoop

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_txnlin

open Iris Iris.BI github_com.mit_pdos.etcd_grove.examples.lib.txnwork

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Assumptions]

theorem opsOf.wp_proof (wp_opOf : opOf.spec (GF := GF) (hG := hG)) :
    opsOf.spec (GF := GF) (hG := hG) :=
  fun x m fr sl ops => opsOf_loop x m fr sl ops (fun op _ => wp_opOf x m fr op)

end proof

end etcd_txnlin
end EtcdGrove
end Perennial
