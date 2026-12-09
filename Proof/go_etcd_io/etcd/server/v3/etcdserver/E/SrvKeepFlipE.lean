/- Lean-first (no Rocq counterpart).

# The first start's `db` row at the crash-mode open's commit and at the `e` flip: the `γk` one-shot (hNS H7, N4 T4
rev. 3, G-F2; coordinator-E #84 7547214090; 2026-12-09)

The `db` row's `dbKeepF` arm holds half of the backend file's one-shot `γk`, pending, and code holds the other half
(`bootstrapContractK`'s pre). At the open's commit, code takes the arm (refuting `dbOpenF` by `γc`'s pending token,
which code holds until then), joins `γk`'s halves and shoots it at the open's inode (`dataDbRow_takeK`). At the `e`
flip, code's copy of the shot refutes the `dbKeepF` arm, so the row is `dbOpenF` (`dataDbRow_openArm`).
(`notes/specs-only/ledger.md`, "T4 rev. 3 (G-F2)".)

Defs tier: lemmas only.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvKeep

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode Fs

section shot
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- (T4 rev. 3) **`γk`'s halves joined and shot** at the open's inode `i0`. -/
theorem dbK_shoot (γk : GName) (i0 : Ino) :
    ⊢ dghostVar (GF := GF) γk (DFrac.own (1 : Qp).half) (none : Option Ino) -∗
      dghostVar γk (DFrac.own (1 : Qp).half) (none : Option Ino) ==∗ dghostVar γk DFrac.discard (some i0) := by
  iintro H1 H2
  imod dghostVar_update_halves (some i0) γk none none $$ H1 H2 with ⟨H1, -⟩
  iapply dghostVar_persist γk _ (some i0) $$ H1

/-- (T4 rev. 3) `γk` pending (any fraction) is not shot. -/
theorem dbK_pending_shot (γk : GName) (q : Qp) (i0 : Ino) :
    dghostVar (GF := GF) γk (DFrac.own q) (none : Option Ino) ∗ dghostVar γk DFrac.discard (some i0) ⊢ False := by
  iintro ⟨H1, H2⟩
  ihave %Hv := dghostVar_agree γk (none : Option Ino) (DFrac.own q) (some i0) DFrac.discard $$ H1 H2
  exfalso; exact absurd Hv (by simp)

/-- (T4 rev. 3, step 10) **The `db` row at the open's commit**: with `γc` pending (code's, `own 1`: `dbOpenF` holds it,
so the row is at its `dbKeepF` arm) and code's half of `γk`, the arm's file and durability condition for the open, and
`γk` shot at the open's inode `i0` (a copy for code; the row closes at `dbOpenF`, which holds no `γk`). -/
theorem dataDbRow_takeK (jm : Ino) (hm : DirCl) (js : Ino) (hs : NamesH) (n : Nat) (blank : Bool) (γc γo γk : GName)
    (i0 : Ino) :
    ⊢ dataDbRow false (some (jm, hm, some (js, hs))) n blank γc γo γk -∗
      dghostVar γc (DFrac.own 1) (none : Option SrvOpenKeyT) -∗
      dghostVar γk (DFrac.own (1 : Qp).half) (none : Option Ino) ==∗
      ⌜dbDurOk js hs n blank⌝ ∗ dbKeepF (G := hG.goose_globalGS) (L := hG.goose_localGS) js hs n blank ∗
        dghostVar γc (DFrac.own 1) (none : Option SrvOpenKeyT) ∗ dghostVar γk DFrac.discard (some i0) := by
  iintro Hrow Hc Hk
  simp only [dataDbRow]
  icases Hrow with (⟨%hok, Hdb, Hk'⟩ | ⟨-, Hop⟩)
  · imod dbK_shoot γk i0 $$ Hk' Hk with #Hs
    imodintro
    iframe Hdb Hc Hs
    ipureintro; exact hok
  · iexfalso
    iunfold dbOpenF at Hop
    icases Hop with ⟨%i, %D, %KB, -, -, -, -, Hc', -⟩
    ihave %Hv := dghostVar_valid_2 γc (none : Option SrvOpenKeyT) (DFrac.own 1) none (DFrac.own 1) $$ Hc Hc'
    exfalso
    have h := DFrac.valid_own_op Hv.1
    exact absurd h (by decide)

/-- (T4 rev. 3, the `e` flip) **The `db` row after the open's commit is `dbOpenF`**: code's copy of `γk`'s shot
refutes the `dbKeepF` arm. -/
theorem dataDbRow_openArm (jm : Ino) (hm : DirCl) (js : Ino) (hs : NamesH) (n : Nat) (blank : Bool) (γc γo γk : GName)
    (i0 : Ino) :
    ⊢ dghostVar γk DFrac.discard (some i0) -∗
      dataDbRow false (some (jm, hm, some (js, hs))) n blank γc γo γk -∗
      ⌜blank = false⌝ ∗ dbOpenF js hs n γc γo := by
  iintro #Hs Hrow
  simp only [dataDbRow]
  icases Hrow with (⟨-, -, Hk⟩ | Hop)
  · iexfalso
    iapply dbK_pending_shot γk _ i0
    iframe Hk Hs
  · iexact Hop

end shot

end EtcdGrove
end Perennial
