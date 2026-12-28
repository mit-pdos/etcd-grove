/-
The proof of `(*limitListenerConn).Close`.
-/
module

public import Spec.go_etcd_io.etcd.client.pkg.v3.transport.limitListenerConn__Close

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode Net go_etcd_io.etcd.client.pkg.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.pkg.v3.transport.Assumptions]
variable [π : NetProtoGS]

theorem transport.limitListenerConn.Close.wp_proof :
    transport.limitListenerConn.Close.spec (GF := GF) (hG := hG) := by
  intro lc ii R
  wp_start as ⟨#Hc, #Hcl⟩
  iunfold transport.isLimitConn at Hc
  icases Hc with ⟨%rel, #HConn, #Hrel, #Honce, #Hf⟩
  iunfold errMethodOk at Hcl
  wp_auto
  wp_bind (App (Val #(methods ii.ty go!"Close" ii.v)) (Val #()))
  iapply Hcl $$ []
  · itrivial
  iintro !> %err ⟨#He, #HR⟩
  wp_auto
  wp_apply _root_.Perennial.sync.Once.wp_Do _ iprop(True) iprop(True) rel $$ []
  · iframe Honce Hf
  iapply HΦ
  iframe He HR

end proof

end EtcdGrove
end Perennial
