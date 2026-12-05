/-
Lean-first (no Rocq counterpart).

# k8s-dist: the compactor machines' linked results (S7/S8, `notes/k8s-dist-k12-scope.md`)

A linking module: the compactor's proofs applied to their callees' linked results. So far its codec,
`compactorCodec`, over `enc`'s (`etcd/dist/enc/Link.lean`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.compactorCodec
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.enc.Link

@[expose] public section

namespace Perennial
namespace EtcdGrove
namespace k8s_dist

open Iris Iris.BI Iris.ProgramLogic Net
open github_com.mit_pdos.etcd_grove.examples.etcd.dist.enc

section linked
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [reg : EtcdGrove.k8s.CompactorRegistry]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.k8s.dist.Assumptions]

/-- The compactor service's codec, linked over `enc`. -/
theorem wp_compactorCodec : compactorCodec.spec (GF := GF) (hG := hG) :=
  compactorCodec.wp_proof EtcdGrove.enc.Enc.wp_Int EtcdGrove.enc.Enc.wp_Str EtcdGrove.enc.Enc.wp_I64
    EtcdGrove.enc.Enc.wp_Bool EtcdGrove.enc.wp_NewDec EtcdGrove.enc.Dec.wp_Int EtcdGrove.enc.Dec.wp_Str
    EtcdGrove.enc.Dec.wp_I64 EtcdGrove.enc.Dec.wp_Bool EtcdGrove.enc.Dec.wp_Done

end linked

#print axioms wp_compactorCodec

end k8s_dist
end EtcdGrove
end Perennial
