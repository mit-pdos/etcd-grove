/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/api/v3discovery/clusterInfo__Len.lean`. Lean-first (discovery, 2026-12-28).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery.clusterInfo__Len

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace v3discovery

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery.Assumptions]

theorem clusterInfo.Len.wp_proof  :
    clusterInfo.Len.spec (GF := GF) (hG := hG) := by
  intro l tok ms
  wp_start as Hc
  iunfold ownCls at Hc
  icases Hc with ⟨%sl, Htok, Hms, Hsl, Hcap⟩
  ihave %Hl := ownSlice_len $$ Hsl
  wp_auto
  rw [show sl.len = W64 (ms.length : Int) by have := Hl.1; have := Hl.2; word]
  iapply HΦ
  isplitl
  · iunfold ownCls
    iexists sl
    iframe
  · ipureintro; have := Hl.1; word
end proof

end v3discovery
end EtcdGrove
end Perennial
