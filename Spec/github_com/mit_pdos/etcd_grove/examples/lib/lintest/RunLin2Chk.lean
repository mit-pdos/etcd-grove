/- Lean-first (no Rocq counterpart).

`RunLin2.specChk`: `RunLin2`'s second spec (K8-29, `notes/specs-only/ledger.md`, 2026-11-28), for a caller whose
porcupine model `m` is not the model its clients are linearized against: the checker's `ModelSpec Sc`
(`isModel Sc m`) apart from the ghost `S` (`applySpec S`, `libState`), with every history linearizable for `S.M`
linearizable for `Sc.M`, and every `S.ioOk` fact an `Sc.ioOk` fact (the k8s dist store checks with `AcceptAll`,
whose model allows everything). The premises on the counts are `RunLin2.spec`'s.
Its generator is `genSpecB`, called only with `0 ≤ id < clients + clients2` (K8-36: the k8s dist store's
`gen` picks the client it indexes `addrs` with from `id`).

**If the library is linearizable, porcupine never reports `Illegal`**, and with no timeout it reports `Ok`; on
`Ok` the second result holds all `clients * ops + clients2 * ops2` operations of the trace (in porcupine's order
for `Sc`), and otherwise none (`nil`: K8-43, `notes/specs-only/ledger.md`); either way with their `S.ioOk` facts,
**linearizable for `S.M`** (in some order), each called no later than it returns (`HistOk`).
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
abbrev RunLin2.specChk : Prop :=
  ∀ (σ : Type) (S : ModelSpec GF σ) (σc : Type) (Sc : ModelSpec GF σc) (m : Model) (apply gen clock : GoFunc)
    (inOk : GoInterface → IProp GF) (libState : σ → IProp GF) (clockVal : w64 → IProp GF) (t0 : w64) (Eapp Eclk : CoPset)
    (clients ops clients2 ops2 dur : w64),
  (∀ h, Theory.Linearizable S.M h → Theory.Linearizable Sc.M h) →
  (∀ i o, S.ioOk i o ⊢ Sc.ioOk i o) →
  (↑lintestN : CoPset) ⊆ ⊤ \ Eapp → (↑lintestN : CoPset) ⊆ ⊤ \ Eclk →
  0 ≤ sint.Z clients → 0 ≤ sint.Z clients2 → sint.Z clients + sint.Z clients2 < 2 ^ 31 →
  0 ≤ sint.Z ops → 0 ≤ sint.Z ops2 →
  sint.Z clients * sint.Z ops + sint.Z clients2 * sint.Z ops2 < 2 ^ 60 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.lintest ∗
      context.isClosedchanInit ∗
      isModel Sc m ∗ applySpec S inOk libState Eapp apply ∗
      genSpecB gen inOk (sint.Z clients + sint.Z clients2) ∗
      clockSpec clockVal Eclk clock ∗ libState S.M.init ∗ clockVal t0 }}
    (App (App (App (App (App (App (App (App (App
      (Val (@! github_com.mit_pdos.etcd_grove.examples.lib.lintest.RunLin2))
      (Val #m)) (Val #apply)) (Val #gen)) (Val #clock)) (Val #clients)) (Val #ops))
      (Val #clients2)) (Val #ops2)) (Val #dur))
  {{ (r : GoString) (lsl : GoSlice), RET (PairV #r #lsl);
      ⌜r ≠ go!"Illegal" ∧ (sint.Z dur ≤ 0 → r = go!"Ok")⌝ ∗
      ∃ lops : List Operation, lsl ↦* lops ∗ opsIoOk S lops ∗
        ⌜(r = go!"Ok" → (lops.length : Int) = sint.Z clients * sint.Z ops + sint.Z clients2 * sint.Z ops2) ∧
          (lops.length : Int) ≤ sint.Z clients * sint.Z ops + sint.Z clients2 * sint.Z ops2 ∧
          Theory.Linearizable S.M (histOf lops) ∧ HistOk lops⌝ }}

end spec

end lintest
end EtcdGrove
end Perennial
