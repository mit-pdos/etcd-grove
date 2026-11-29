/-
Lean-first (no Rocq counterpart).

# k8s-dist: exported results (`examples/k8s/dist`)

* **`realCheck_of_shared`** (K12a-8, 2026-11-29): where Kubernetes' own checker applies, the store's
  verdict implies it. `RunStore` no longer runs Kubernetes' checker (`Seeded.RealCheck`, the driver's
  `realCheck` at the seeded store; the user's decision, 2026-11-29, `notes/k8s-dist-k12-scope.md`): on a
  history the store's semantic model with foreign revisions accepts (`pMF g0 decOp`, the model porcupine
  checks through `SharedModel`, `CheckShared`), failure-free (`FailureFreeL`, as `FailureFree` answers) and
  showing no foreign revision (`NoForeignOk`, as `Seeded.NoForeign` answers), `Seeded.RealCheck` never
  answers `Illegal`. So the panic `RunStore` had on Kubernetes' checker's `Illegal` could never fire. The proof:
  `noForeign_erase` (through `storeLin_real`, `StoreCheck.lean`) turns the semantic model's linearization into
  one of Kubernetes' model (`kSpec g0`), and `Seeded.RealCheck`'s linked triple (`k8s/etcd3/Link.lean`) takes
  that. The other premises are `Seeded.RealCheck.spec`'s. `#print axioms` below: `realCheck`'s own trust base (the
  single-process theorem's: `promSrvMetrics`, `cmp.Diff.wp_proof_eventRefs`, `meta.SetList.wp_proof_objList`,
  `reflect.DeepEqual.wp_proof_k8s`, `encoding.json.Marshal.wp_proof`), no new axiom, no `sorry`.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.StoreCheck
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Link

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace k8s_dist

open Iris Iris.BI
open k8s_etcd3 k8s_correctness
open github_com.anishathalye.porcupine
open github_com.anishathalye.porcupine.Theory
open github_com.mit_pdos.etcd_grove.examples.k8s.etcd3 (Input Output Seeded)

section linked
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Assumptions]
variable [NaInvG GF]
variable [reg : EtcdGrove.k8s.CompactorRegistry]

/-- See the file header. -/
theorem realCheck_of_shared [HasExt reflectExt]
    (s : Seeded) (g0 : HSt) (sl : GoSlice) (lops : List Operation) (xs : List (Input × Output))
    (π : List Nat) (m : w64) (dur : w64) (dq : DFrac)
    (hops : List.Forall₂ (fun o p => o.Input' = boxIn p.1 ∧ o.Output' = boxOut p.2) lops xs)
    (hw : HWf g0)
    (hseed : ∀ g ∈ g0.hist, ∀ it ∈ g.items, uint.nat it.obj'.ResourceVersion' ≤ uint.nat g0.st.rv)
    (hshared : IsLinearization (pMF g0 decOp) (histOf lops) π)
    (hnf : NoForeignOk g0.st.rv xs m)
    (hff : ∀ o ∈ lops, ∀ x y, o.Input' = boxIn x → o.Output' = boxOut y → okOut x y = true)
    (hok : HistOk lops) (hrun : RunOk g0) (h63 : uint.nat g0.st.rv + lops.length < 2 ^ 63)
    (h60 : g0.st.items.length < 2 ^ 60) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3 ∗
        context.isClosedchanInit ∗ storeOwn s.st0' g0.st ∗ sl ↦*{dq} lops ∗
        opsIoOk (k8setcd3S g0) lops }}
      (App (App (Val #(methods Seeded.ty go!"RealCheck" #s)) (Val #sl)) (Val #dur))
    {{ (r : GoString), RET #r; ⌜r ≠ go!"Illegal" ∧ (sint.Z dur ≤ 0 → r = go!"Ok")⌝ }} := by
  have hffl : FailureFreeL xs := fun p hp => by
    obtain ⟨o, ho, h1, h2⟩ := forall₂_mem_right hops p hp
    exact hff o ho p.1 p.2 h1 h2
  exact Seeded.wp_RealCheck s g0 sl lops dur dq
    ⟨π, storeLin_real (sem := sem) (package_sem := package_sem) g0 lops xs π m hops hw hseed hnf hffl hshared⟩
    hok hff hrun h63 h60

end linked

#print axioms realCheck_of_shared

end k8s_dist
end EtcdGrove
end Perennial
