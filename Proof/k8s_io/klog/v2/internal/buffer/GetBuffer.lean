/-
Proof of `Spec/k8s_io/klog/v2/internal/buffer/GetBuffer.lean`, over the translated body (2026-12-28).
-/
module

public import Spec.k8s_io.klog.v2.internal.buffer.GetBuffer
public import Perennial.Proof.sync.Link
public import Perennial.Proof.bytes.Link

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : k8s_io.klog.v2.internal.buffer.Assumptions]

theorem klog.GetBuffer.wp_proof : klog.GetBuffer.spec (GF := GF) (hG := hG) := by
  wp_start
  ihave #Hk : (k8s_io.apiserver.pkg.storage.etcd3.klogBufferInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  iunfold k8s_io.apiserver.pkg.storage.etcd3.klogBufferInit at Hk
  icases Hk with ⟨%f, %hf, #Hpool⟩
  try wp_auto
  wp_apply sync.Pool.wp_Get _ _ iprop(True) _ $$ [$Hpool] as %x ⟨Hx, -⟩
  icases Hx with (Hx | %Hx)
  · iunfold k8s_io.apiserver.pkg.storage.etcd3.klogPooled at Hx
    icases Hx with ⟨%b, %bs, %hx, Hb⟩
    subst hx
    iunfold k8s_io.apiserver.pkg.storage.etcd3.klogBufferOwn at Hb
    icases Hb with ⟨Hb, Ht⟩
    try wp_auto
    wp_apply bytes.Buffer.wp_Reset $$ [$Hb] as Hb
    try wp_auto
    iapply HΦ
    unfold k8s_io.apiserver.pkg.storage.etcd3.klogBufferOwn
    iframe Hb Ht
  · exact absurd Hx.1 hf

end proof

end EtcdGrove
end Perennial
