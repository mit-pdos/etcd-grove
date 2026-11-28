/- Lean-first (no Rocq counterpart).

`Seeded.RealCheck(ops, timeout)` (`export.go`, K8-8): `realCheck(s.st0, ops, timeout)`, exported for the
distributed driver (`RunStore`); `realCheck`'s spec at the seeded store `s.st0`.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.RealMS
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.RealRun
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.MDefs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace k8s_etcd3

open Iris Iris.BI k8s_correctness
open github_com.mit_pdos.etcd_grove.examples.k8s.etcd3 (Input mstore Seeded)

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [reg : EtcdGrove.k8s.CompactorRegistry]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Assumptions]

/-- See the file header. -/
abbrev Seeded.RealCheck.spec : Prop :=
  ∀ (s : Seeded) (g0 : HSt) (sl : GoSlice) (lops : List github_com.anishathalye.porcupine.Operation)
    (dur : w64),
  github_com.anishathalye.porcupine.Theory.IsLinearization (linkv.pM (kSpec g0) decOp)
    (github_com.anishathalye.porcupine.histOf lops) (List.range lops.length) →
  github_com.anishathalye.porcupine.HistOk lops →
  (∀ o ∈ lops, ∀ x y, o.Input' = boxIn x → o.Output' = boxOut y → okOut x y = true) →
  RunOk g0 → uint.nat g0.st.rv + lops.length < 2 ^ 63 → g0.st.items.length < 2 ^ 60 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3 ∗
      context.isClosedchanInit ∗ storeOwn s.st0' g0.st ∗ sl ↦* lops ∗
      github_com.anishathalye.porcupine.opsIoOk (k8setcd3S g0) lops }}
    (App (App (Val #(methods Seeded.ty go!"RealCheck" #s)) (Val #sl)) (Val #dur))
  {{ (r : GoString), RET #r; ⌜r ≠ go!"Illegal" ∧ (sint.Z dur ≤ 0 → r = go!"Ok")⌝ }}

end spec

end k8s_etcd3
end EtcdGrove
end Perennial
