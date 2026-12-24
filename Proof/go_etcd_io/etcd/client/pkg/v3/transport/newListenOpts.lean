/-
The proof of `transport.newListenOpts`.
-/
module

public import Spec.go_etcd_io.etcd.client.pkg.v3.transport.newListenOpts
public import Spec.go_etcd_io.etcd.client.pkg.v3.transport.ListenerOptions__applyOpts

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

theorem transport.newListenOpts.wp_proof
    (hApply : transport.ListenerOptions.applyOpts.spec (GF := GF) (hG := hG)) :
    transport.newListenOpts.spec (GF := GF) (hG := hG) := by
  intro sl dq fs us
  wp_start as ⟨Hsl, #Hopts⟩
  wp_auto
  wp_apply hApply _ _ sl dq fs us $$ [«$r0» Hsl] as ⟨Hlo, Hsl⟩
  · iframe «$r0» Hsl Hopts
  wp_auto
  iapply HΦ
  unfold transport.optsOf
  iframe

end proof

end EtcdGrove
end Perennial
