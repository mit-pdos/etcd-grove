/- Lean-first (no Rocq counterpart).

`RunLin2.specChk`: **the one spec of `RunLin2`** (proved by `RunLin2.wp_proofChk`; `RunLin2.spec` is its
corollary at `Sc := S`, `RunLin2.spec_of_specChk`, etcd-grove-03 2026-11-29, `notes/specs-only/ledger.md`). The
caller's porcupine model `m` may differ from the model its clients are linearized against: the checker's
`ModelSpec Sc` (`isModel Sc m`) apart from the ghost `S` (`applySpec S`, `libState`), with every history
linearizable for `S.M` linearizable for `Sc.M`, and every `S.ioOk` fact an `Sc.ioOk` fact (the k8s dist store checks
with `AcceptAll`, whose model allows everything; a caller with one model takes `Sc := S`). The premises on the counts
are `0 ≤ clients`, `0 ≤ clients2`, `clients + clients2 < 2^31`, `0 ≤ ops`, `0 ≤ ops2`, and the trace's length
`clients * ops + clients2 * ops2 < 2^60`. Its generator is `genSpecB`, called only with `0 ≤ id < clients + clients2`
(K8-36: the k8s dist store's `gen` picks the client it indexes `addrs` with from `id`; `genSpec` implies it).

**If the library is linearizable, porcupine never reports `Illegal`**, and with no timeout it reports `Ok`; on
`Ok` the second result holds all `clients * ops + clients2 * ops2` operations of the trace, in porcupine's order,
which linearizes them for `Sc` (`IsLinearization Sc.M … (List.range _)`), and otherwise none (`nil`: K8-43,
`notes/specs-only/ledger.md`); either way with their `S.ioOk` facts, **linearizable for `S.M`** (in some order),
each called no later than it returns (`HistOk`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.lintest.Defs
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.lintest.RunLin2

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace lintest

open Iris Iris.BI Iris.ProofMode github_com.anishathalye.porcupine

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
        ⌜(r = go!"Ok" → (lops.length : Int) = sint.Z clients * sint.Z ops + sint.Z clients2 * sint.Z ops2 ∧
            Theory.IsLinearization Sc.M (histOf lops) (List.range lops.length)) ∧
          (lops.length : Int) ≤ sint.Z clients * sint.Z ops + sint.Z clients2 * sint.Z ops2 ∧
          Theory.Linearizable S.M (histOf lops) ∧ HistOk lops⌝ }}

/-- **`RunLin2.spec` is a corollary** (one model: `Sc := S`): the premises on `Sc` hold trivially, `genSpec` gives
`genSpecB` (`genSpec_genSpecB`), and on `Ok` porcupine's order linearizes the history for `S.M`. -/
theorem RunLin2.spec_of_specChk (h : RunLin2.specChk (GF := GF) (hG := hG)) :
    RunLin2.spec (GF := GF) (hG := hG) := by
  intro σ S m apply gen clock inOk libState clockVal t0 Eapp Eclk clients ops clients2 ops2 dur
    HEapp HEclk Hc0 Hc20 Hc31 Hops Hops2 Hbound
  iintro %Φ ⟨Hi, Hc, Hm, Ha, Hg, Hk, Hl, Ht⟩ HΦ
  iapply (h σ S σ S m apply gen clock inOk libState clockVal t0 Eapp Eclk clients ops clients2 ops2 dur
    (fun _ hl => hl) (fun _ _ => .rfl) HEapp HEclk Hc0 Hc20 Hc31 Hops Hops2 Hbound) $$ [Hi Hc Hm Ha Hg Hk Hl Ht]
  · iframe
    iapply genSpec_genSpecB
    iexact Hg
  inext
  iintro %r %lsl ⟨%Hr, %lops, Hs, Hio, %Hl⟩
  iapply HΦ
  isplitr
  · ipureintro; exact Hr
  iintro %Hok
  iexists lops
  iframe
  ipureintro
  exact ⟨(Hl.1 Hok).1, (Hl.1 Hok).2, Hl.2.2.2⟩

end spec

end lintest
end EtcdGrove
end Perennial
