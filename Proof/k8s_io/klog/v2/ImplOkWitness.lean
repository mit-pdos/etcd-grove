/-
**Witnesses of klog's `implOk` axioms** (etcd-grove#94 N9a): `X.implSpec` of a concrete model body, proved in every
semantics instance, so that reading the opaque `X.impl` as the model turns the axiom into a theorem (coordinator-E
7742304004, 7742502006). `output`'s model returns; `FormatHeader`'s appends one byte.
-/
module

public import Proof.k8s_io.klog.v2.ImplOk
public import Perennial.Proof.bytes.Link

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section witnesses
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- `output`'s model: it returns. -/
theorem klog.loggingT.output.implOk_witness :
    klog.loggingT.output.implSpec (GF := GF) (hG := hG)
      (λ: "l", λ: "s", λ: "logger", λ: "buf", λ: "depth", λ: "file", λ: "line", λ: "also", #() : val) := by
  intro s b bs depth file line hs
  wp_start as -
  iapply HΦ
  itrivial

/-- `FormatHeader`'s model: it appends one byte. -/
theorem klog.Buffer.FormatHeader.implOk_witness [k8s_io.klog.v2.internal.buffer.Assumptions] :
    klog.Buffer.FormatHeader.implSpec (GF := GF) (hG := hG)
      (λ: "buf", λ: "s", λ: "file", λ: "line", λ: "now",
        (App (Val (GoInstruction (MethodResolve (go.GoType.PointerType bytes.Buffer.ty) go!"WriteByte")))
          (App (Val (GoInstruction (StructFieldRef k8s_io.klog.v2.internal.buffer.Buffer.ty go!"Buffer"))) (Var "buf"))) #(W8 73);; #() : val) := by
  intro b bs s file line now loc hs hloc
  wp_start as ⟨-, Hb⟩
  iunfold k8s_io.apiserver.pkg.storage.etcd3.klogBufferOwn at Hb
  icases Hb with ⟨Hb, Ht⟩
  try wp_auto
  wp_apply bytes.Buffer.wp_WriteByte $$ [$Hb] as Hb
  try wp_auto
  iapply HΦ
  unfold k8s_io.apiserver.pkg.storage.etcd3.klogBufferOwn
  iframe Hb Ht
  ipureintro
  simp

end witnesses

end EtcdGrove
end Perennial
