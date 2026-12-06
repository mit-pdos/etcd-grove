/- Lean-first (no Rocq counterpart).

`perclient.runClient(id, ops, gen, apply, clock)` (perclient.go): lintest's `runClient`
(`Spec/.../lib/lintest/runClient.lean`) for a client `id < clients`, whose calls are
`apply(id, i)` (`applySpecId`), each given one of the client's per-call resources `P id`: it
starts with `ops` of them (`calls`); its inputs come from `gen(id)` (`genSpecId`), and the post
keeps the generator's fact `inOk id` on each of its operations' inputs, and each call's
resource `Q id i o` (`applySpecId`'s, exclusive) on each of its operations, and a time receipt
`⧗ ops`, one per operation (each iteration's `append` resolution step), which bounds the
operations by the step bound (`History.spec`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.lintest.perclient.Defs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace perclient

open Iris Iris.BI github_com.anishathalye.porcupine lintest

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.lib.lintest.perclient.Assumptions]

/-- See the file header. -/
abbrev runClient.spec : Prop :=
  ∀ (σ : Type) (F : LinFam GF σ) (inOk : w64 → GoInterface → IProp GF)
    (Q : w64 → GoInterface → GoInterface → IProp GF) (libState : σ → IProp GF)
    (P : Nat → IProp GF) (clockVal : w64 → IProp GF)
    (Eapp Eclk : CoPset) (n : Nat) (γ : GName) (apply gen clock : GoFunc) (id ops lr clients : w64),
  (↑lintestN : CoPset) ⊆ ⊤ \ Eapp → (↑lintestN : CoPset) ⊆ ⊤ \ Eclk → 0 ≤ sint.Z id → sint.Z id < sint.Z clients →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.lintest.perclient ∗
      decApplySpecId F inOk Q libState Eapp clients P apply ∗ genSpecId gen inOk ∗ clockSpec clockVal Eclk clock ∗
      inv lintestN (linInv (liftM F.M) libState clockVal n γ) ∗
      clientTok (α := OpV × F.D) γ (sint.nat id) ([], lr) ∗
      calls (P (sint.nat id)) (sint.nat ops) ∗ applyTok }}
    (App (App (App (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.lib.lintest.perclient.runClient))
      (Val #id)) (Val #ops)) (Val #gen)) (Val #apply)) (Val #clock))
  {{ (sl : GoSlice), RET #sl;
      ∃ (hc : List Operation) (Lc : List ((OpV × F.D) × w64)) (lr' : w64),
        sl ↦* hc ∗ clientTok γ (sint.nat id) (Lc, lr') ∗
        ⌜ClientOk id hc (Lc.map prjRec) ∧ Lc.length = sint.nat ops⌝ ∗ decsOk F (Lc.map Prod.fst) ∗
        ([∗list] o ∈ hc, □ inOk id o.Input') ∗ ([∗list] o ∈ hc, Q id o.Input' o.Output') ∗
        applyTok ∗ ⧗ (sint.nat ops) }}

end spec

end perclient
end EtcdGrove
end Perennial
