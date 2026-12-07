/- Lean-first (no Rocq counterpart).

`RunLin2.specChk`: **the one spec of `RunLin2`** (proved by `RunLin2.wp_proofChk`; `RunLin2.spec` is its
corollary at `Sc := S`, `RunLin2.spec_of_specChk`, etcd-grove-03 2026-11-29, `notes/specs-only/ledger.md`). The
caller's porcupine model `m` may differ from the model its clients are linearized against: the checker's
`ModelSpec`s `Sc L` (`isModel (Sc L) m`, for every table `L` of the family `F`, `LinFam`) apart from the ghost
family `F` (`decApplySpec F`, `libState`), with every history linearizable for `(F.S L).M` linearizable for
`(Sc L).M`, and every `(F.S L).ioOk` fact an `(Sc L).ioOk` fact (the k8s dist store checks with `AcceptAll`, whose
model allows everything; a caller with one model takes `Sc := F.S`). The table `L` is chosen after the clients
return, from their operations' decodings (D1, kv scw 2026-12-06: an operation's values may hold pointers). The premises on the counts
are `0 ≤ clients`, `0 ≤ clients2`, `clients + clients2 < 2^31`, `0 ≤ ops`, `0 ≤ ops2`, and the trace's length
`clients * ops + clients2 * ops2 < 2^60`. Its generator is `genSpecB`, called only with `0 ≤ id < clients + clients2`
(K8-36: the k8s dist store's `gen` picks the client it indexes `addrs` with from `id`; `genSpec` implies it).

**If the library is linearizable, porcupine never reports `Illegal`**, and with no timeout it reports `Ok`; on
`Ok` the second result holds all `clients * ops + clients2 * ops2` operations of the trace, in porcupine's order,
which linearizes them for `Sc L` (`IsLinearization (Sc L).M … (List.range _)`), and otherwise none (`nil`: K8-43,
`notes/specs-only/ledger.md`); either way with their `(F.S L).ioOk` facts, **linearizable for `(F.S L).M`** (in some order),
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
  ∀ (σ : Type) (F : LinFam GF σ) (σc : Type) (Sc : F.T → ModelSpec GF σc) (m : Model)
    (apply gen clock : GoFunc)
    (inOk : GoInterface → IProp GF) (libState : σ → IProp GF) (clockVal : w64 → IProp GF) (t0 : w64) (Eapp Eclk : CoPset)
    (clients ops clients2 ops2 dur : w64),
  (∀ L h, Theory.Linearizable (F.S L).M h → Theory.Linearizable (Sc L).M h) →
  (∀ L i o, (F.S L).ioOk i o ⊢ (Sc L).ioOk i o) →
  (↑lintestN : CoPset) ⊆ ⊤ \ Eapp → (↑lintestN : CoPset) ⊆ ⊤ \ Eclk →
  0 ≤ sint.Z clients → 0 ≤ sint.Z clients2 → sint.Z clients + sint.Z clients2 < 2 ^ 31 →
  0 ≤ sint.Z ops → 0 ≤ sint.Z ops2 →
  sint.Z clients * sint.Z ops + sint.Z clients2 * sint.Z ops2 < 2 ^ 60 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.lintest ∗
      context.isClosedchanInit ∗
      (□ ∀ L, isModel (Sc L) m) ∗ decApplySpec F inOk libState Eapp apply ∗
      genSpecB gen inOk (sint.Z clients + sint.Z clients2) ∗
      clockSpec clockVal Eclk clock ∗ libState F.M.init ∗ clockVal t0 }}
    (App (App (App (App (App (App (App (App (App
      (Val (@! github_com.mit_pdos.etcd_grove.examples.lib.lintest.RunLin2))
      (Val #m)) (Val #apply)) (Val #gen)) (Val #clock)) (Val #clients)) (Val #ops))
      (Val #clients2)) (Val #ops2)) (Val #dur))
  {{ (r : GoString) (lsl : GoSlice), RET (PairV #r #lsl);
      ⌜r ≠ go!"Illegal" ∧ (sint.Z dur ≤ 0 → r = go!"Ok")⌝ ∗
      ∃ (lops : List Operation) (L : F.T), lsl ↦* lops ∗ opsIoOk (F.S L) lops ∗
        ⌜(r = go!"Ok" → (lops.length : Int) = sint.Z clients * sint.Z ops + sint.Z clients2 * sint.Z ops2 ∧
            Theory.IsLinearization (Sc L).M (histOf lops) (List.range lops.length)) ∧
          (lops.length : Int) ≤ sint.Z clients * sint.Z ops + sint.Z clients2 * sint.Z ops2 ∧
          Theory.Linearizable (F.S L).M (histOf lops) ∧ HistOk lops⌝ }}

/-- **`RunLin2.spec` is a corollary** (`Sc := F.S`): the premises on `Sc` hold trivially, `genSpec` gives
`genSpecB` (`genSpec_genSpecB`), and on `Ok` porcupine's order linearizes the history for `(F.S L).M`. -/
theorem RunLin2.spec_of_specChk (h : RunLin2.specChk (GF := GF) (hG := hG)) :
    RunLin2.spec (GF := GF) (hG := hG) := by
  intro σ F m apply gen clock inOk libState clockVal t0 Eapp Eclk clients ops clients2 ops2 dur
    HEapp HEclk Hc0 Hc20 Hc31 Hops Hops2 Hbound
  iintro %Φ ⟨Hi, Hc, Hm, Ha, Hg, Hk, Hl, Ht⟩ HΦ
  iapply (h σ F σ F.S m apply gen clock inOk libState clockVal t0 Eapp Eclk clients ops clients2 ops2 dur
    (fun _ _ hl => hl) (fun _ _ _ => .rfl) HEapp HEclk Hc0 Hc20 Hc31 Hops Hops2 Hbound) $$ [Hi Hc Hm Ha Hg Hk Hl Ht]
  · iframe
    iapply genSpec_genSpecB
    iexact Hg
  inext
  iintro %r %lsl ⟨%Hr, %lops, %L, Hs, Hio, %Hl⟩
  iapply HΦ
  isplitr
  · ipureintro; exact Hr
  iintro %Hok
  iexists lops, L
  iframe
  ipureintro
  exact ⟨(Hl.1 Hok).1, (Hl.1 Hok).2, Hl.2.2.2⟩

end spec

end lintest
end EtcdGrove
end Perennial
