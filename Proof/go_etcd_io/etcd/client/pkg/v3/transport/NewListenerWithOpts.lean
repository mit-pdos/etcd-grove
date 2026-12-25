/-
The proof of `transport.NewListenerWithOpts`, over `newListener`'s spec.
-/
module

public import Spec.go_etcd_io.etcd.client.pkg.v3.transport.NewListenerWithOpts
public import Spec.go_etcd_io.etcd.client.pkg.v3.transport.newListener

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode Net go_etcd_io.etcd.client.pkg.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.pkg.v3.transport.Assumptions]
variable [π : NetProtoGS]

theorem transport.NewListenerWithOpts.wp_proof
    (hNew : transport.newListener.spec (GF := GF) (hG := hG)) :
    transport.NewListenerWithOpts.spec (GF := GF) (hG := hG) := by
  intro scheme sl dq fs us ds dt so ti la P Q h1 h2 h3 hso hlc
  wp_start as ⟨#Ha, Hsl, #Hopts, Hso, Hti⟩
  wp_auto
  wp_apply hNew scheme sl dq fs us ds dt so ti la P Q h1 h2 h3 hso hlc $$ [Hsl Hso Hti] as %l %err H
  · iframe Ha Hsl Hopts Hso Hti
  iapply HΦ $$ H

end proof

end EtcdGrove
end Perennial
