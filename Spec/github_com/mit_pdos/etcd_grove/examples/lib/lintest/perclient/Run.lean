/- Lean-first (no Rocq counterpart).

`perclient.Run(model, apply, gen, clock, clients, ops, timeout)` (perclient.go): lintest's `Run`
(`Spec/.../lib/lintest/Run.lean`, whose header says what the premises mean) with an `apply` told
which client calls it: client `id`'s operations are `apply(id, i)`. The one difference in the
premises is `applySpecId` (at the per-call resource `Q := True`, which `Run` does not use) (`Proof/.../lintest/perclient/Defs.lean`): `apply(id, ·)` is logically
atomic for every client index `0 ≤ id < clients`, each call given one of client `id`'s per-call
resources `P id`, of which each client starts with `ops` (`calls`), and an input `gen(id)` returned
with `inOk id` (`genSpecId`). `Run` is `History` (`perclient/History.lean`, same premises) then
porcupine's check of its trace (the bounds on `clients` and `ops` are `History`'s, whose header says why). The conclusion is lintest's: porcupine never
reports `Illegal`, and `Ok` with no timeout.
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
abbrev Run.spec : Prop :=
  ∀ (σ : Type) (F : LinFam GF σ) (m : Model) (apply gen clock : GoFunc)
    (inOk : w64 → GoInterface → IProp GF) (libState : σ → IProp GF) (P : Nat → IProp GF)
    (clockVal : w64 → IProp GF) (t0 : w64) (Eapp Eclk : CoPset) (clients ops dur : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.lintest.perclient ∗
      context.isClosedchanInit ∗
      (□ ∀ L, isModel (F.S L) m) ∗
      decApplySpecId F inOk (fun _ _ _ => iprop(True)) libState Eapp clients P apply ∗ genSpecId gen inOk ∗
      clockSpec clockVal Eclk clock ∗ libState F.M.init ∗ clockVal t0 ∗
      ([∗list] c ∈ List.range (sint.nat clients), calls (P c) (sint.nat ops)) ∗
      ⌜(↑lintestN : CoPset) ⊆ ⊤ \ Eapp ∧ (↑lintestN : CoPset) ⊆ ⊤ \ Eclk ∧ 0 ≤ sint.Z clients ∧
        sint.Z clients < 2 ^ 31 ∧ 0 ≤ sint.Z ops ∧
        (sint.Z clients * sint.Z ops < 2 ^ 60 ∨ receiptBound GF ≤ 2 ^ 60)⌝ }}
    (App (App (App (App (App (App (App
      (Val (@! github_com.mit_pdos.etcd_grove.examples.lib.lintest.perclient.Run))
      (Val #m)) (Val #apply)) (Val #gen)) (Val #clock)) (Val #clients)) (Val #ops))
      (Val #dur))
  {{ (r : GoString), RET #r; ⌜r ≠ go!"Illegal" ∧ (sint.Z dur ≤ 0 → r = go!"Ok")⌝ }}

end spec

end perclient
end EtcdGrove
end Perennial
