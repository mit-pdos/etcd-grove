/- Lean-first (no Rocq counterpart).

`perclient.History(apply, gen, clock, clients, ops)` (perclient.go): `perclient.Run`'s clients
(`Spec/.../lib/lintest/perclient/Run.lean`, whose premises these are), without porcupine's check:
it returns their trace, every operation of a client `0 ≤ id < clients`, with the generator's fact
`inOk id` on its input (`genSpecId`), the call's resource `Q id i o` (`applySpecId`'s, exclusive), what porcupine's check needs of it (`opsIoOk`, `HistOk`), and
`clients * ops` operations in all, whose history is linearizable against the model.

The bounds: `addBudget thr clients` is `wg.Add(1)`'s (perclient.go:53; `WaitGroup`'s counter is an
`int32`, the goroutines added and not done): `clients < 2^31`, or the adder's level-`0` token and
`2 * threadBound GF ≤ 2^31` (the live goroutines bound the counter), given back in the post. The trace's length below `2^60` is porcupine's
(`HistOk`, what its check takes), not the Go code's: it holds when `clients * ops < 2^60`, or when the
step bound does, `receiptBound GF ≤ 2^60` (each operation takes a Go step, so a trace of `receiptBound GF`
operations is beyond the executions covered: a time receipt per operation, `runClient.spec`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.lintest.perclient.Defs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace perclient

open Iris Iris.BI github_com.anishathalye.porcupine github_com.anishathalye.porcupine.Theory lintest

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.lib.lintest.perclient.Assumptions]

/-- See the file header. -/
abbrev History.spec : Prop :=
  ∀ (σ : Type) (F : LinFam GF σ) (apply gen clock : GoFunc)
    (inOk : w64 → GoInterface → IProp GF) (Q : w64 → GoInterface → GoInterface → IProp GF)
    (libState : σ → IProp GF) (P : Nat → IProp GF)
    (clockVal : w64 → IProp GF) (t0 : w64) (Eapp Eclk : CoPset) (clients ops : w64) (thr : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.lintest.perclient ∗
      decApplySpecId F inOk Q libState Eapp clients P apply ∗ genSpecId gen inOk ∗
      clockSpec clockVal Eclk clock ∗ libState F.M.init ∗ clockVal t0 ∗
      ([∗list] c ∈ List.range (sint.nat clients), calls (P c) (sint.nat ops)) ∗ addBudget thr clients ∗
      ⌜(↑lintestN : CoPset) ⊆ ⊤ \ Eapp ∧ (↑lintestN : CoPset) ⊆ ⊤ \ Eclk ∧ 0 ≤ sint.Z clients ∧
        0 ≤ sint.Z ops ∧
        (sint.Z clients * sint.Z ops < 2 ^ 60 ∨ receiptBound GF ≤ 2 ^ 60)⌝ }}
    (App (App (App (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.lib.lintest.perclient.History))
      (Val #apply)) (Val #gen)) (Val #clock)) (Val #clients)) (Val #ops))
  {{ (sl : GoSlice) (hs : List Operation), RET #sl; ∃ L : F.T,
      sl ↦* hs ∗ ownSliceCap Operation sl (DFrac.own 1) ∗ opsIoOk (F.S L) hs ∗
      ([∗list] o ∈ hs, □ inOk o.ClientId' o.Input') ∗
      ([∗list] o ∈ hs, Q o.ClientId' o.Input' o.Output') ∗ addBudgetBack thr ∗
      ⌜HistOk hs ∧ Linearizable (F.S L).M (histOf hs) ∧ (hs.length : Int) = sint.Z clients * sint.Z ops ∧
        ∀ o ∈ hs, 0 ≤ sint.Z o.ClientId' ∧ sint.Z o.ClientId' < sint.Z clients⌝ }}

end spec

end perclient
end EtcdGrove
end Perennial
