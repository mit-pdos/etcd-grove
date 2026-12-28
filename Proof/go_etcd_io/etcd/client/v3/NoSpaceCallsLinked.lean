/- Lean-first (no Rocq counterpart).

# The client's calls no server answers "no space", linked (#89; `NoSpaceCalls.lean`)
-/
module

public import Proof.go_etcd_io.etcd.client.v3.LinkMembers
public import Proof.go_etcd_io.etcd.client.v3.kv__GetNS
public import Proof.go_etcd_io.etcd.client.v3.kv__DeleteNS
public import Proof.go_etcd_io.etcd.client.v3.kv__CompactNS

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace client

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

theorem v3.kv.wp_GetNS [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] :
    EtcdGrove.client.kv.Get.specNS (GF := GF) (hG := hG) :=
  kv.Get.wp_proofNS (EtcdGrove.kv.Get.wp_proofGenericCtx v3.wp_NewOp v3.kv.wp_DoG v3.wp_ContextError)

theorem v3.kv.wp_DeleteNS [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] :
    EtcdGrove.client.kv.Delete.specNS (GF := GF) (hG := hG) :=
  kv.Delete.wp_proofNS v3.kv.wp_DeleteGE

theorem v3.kv.wp_CompactNS [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] :
    EtcdGrove.client.kv.Compact.specNS (GF := GF) (hG := hG) :=
  kv.Compact.wp_proofNS v3.kv.wp_CompactGE

end proof

end client
end EtcdGrove
end Perennial
