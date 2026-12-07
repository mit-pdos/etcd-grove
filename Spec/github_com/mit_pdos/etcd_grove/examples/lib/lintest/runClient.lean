/- Lean-first (no Rocq counterpart).

`runClient(id, ops, gen, apply, clock)` (lintest.go): one client's loop, under `Run`'s
invariant (`linInv`, `Proof/.../lintest/Defs.lean`). It starts with its ghost value empty
(`clientTok γ id ([], lr)`) and returns its trace `hc` (one `Operation` per call of `apply`,
`ops` of them if `ops ≥ 0`; each input is from `gen`, so `apply` gets an input with
`inOk`), with its records `Lc` in the ghost log, each with its decoding (`LinFam`, `inlRec`; under
the invariant `linInvP`, whose log also holds the operations committed and not yet returned, their
decodings chosen at return, `decApplySpec`): the trace's
operation `j` is the client's `j`-th linearized operation, called before and returned after its
linearization point (`ClientOk`, on the records without their decodings), and each record's
operation holds its decoding (`decsOk`). It runs on a goroutine of its own and is given that
goroutine's thread token, which it lends to each call of `apply` (`decApplySpec`) and gives back.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.lintest.Defs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace lintest

open Iris Iris.BI github_com.anishathalye.porcupine

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.lib.lintest.Assumptions]

/-- See the file header. -/
abbrev runClient.spec : Prop :=
  ∀ (σ : Type) (F : LinFam GF σ) (inOk : GoInterface → IProp GF) (libState : σ → IProp GF)
    (clockVal : w64 → IProp GF)
    (Eapp Eclk : CoPset) (n : Nat) (γ : GName) (apply gen clock : GoFunc) (id ops lr : w64),
  (↑lintestN : CoPset) ⊆ ⊤ \ Eapp → (↑lintestN : CoPset) ⊆ ⊤ \ Eclk → 0 ≤ sint.Z id → sint.Z id < n →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.lintest ∗
      decApplySpec F inOk libState Eapp apply ∗ genSpecB gen inOk n ∗ clockSpec clockVal Eclk clock ∗
      inv lintestN (linInvP F libState clockVal n γ) ∗
      clientTok (α := OpV × (F.D ⊕ Nat)) γ (sint.nat id) ([], lr) ∗ threadTok }}
    (App (App (App (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.lib.lintest.runClient))
      (Val #id)) (Val #ops)) (Val #gen)) (Val #apply)) (Val #clock))
  {{ (sl : GoSlice), RET #sl;
      ∃ (hc : List Operation) (Lc : List ((OpV × F.D) × w64)) (lr' : w64),
        sl ↦* hc ∗ clientTok γ (sint.nat id) (Lc.map inlRec, lr') ∗
        ⌜ClientOk id hc (Lc.map prjRec) ∧ Lc.length = sint.nat ops⌝ ∗ decsOk F (Lc.map Prod.fst) ∗
        threadTok }}

end spec

end lintest
end EtcdGrove
end Perennial
