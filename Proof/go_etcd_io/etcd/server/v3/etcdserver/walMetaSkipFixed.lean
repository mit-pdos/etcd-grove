/-
The proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/walMetaSkipFixed.lean`: the premise rules out
the panic branch. Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.walMetaSkipFixed

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

theorem walMetaSkipFixed.wp_proof : walMetaSkipFixed.spec (GF := GF) (hG := hG) := by
  intro b bs dq i size Hle
  wp_start as Hb
  ihave %Hlen := ownSlice_len _ _ _ $$ Hb
  wp_auto
  wp_if_destruct
  · exfalso
    obtain ⟨Hl, -⟩ := Hlen
    word
  · try wp_auto
    iapply HΦ
    iframe

end proof

end EtcdGrove
end Perennial
