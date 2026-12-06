/-
Lean-first (no Rocq counterpart).

# lintest/perclient: the specs' vocabulary (2026-11-22)

`applySpecId S inOk Q libState Eapp clients P f`: lintest's `applySpec` (`lintest/Defs.lean`) for a
library `f` that is told which client calls it: `f(id, i)`, for a client index `0 ≤ id < clients`,
is logically atomic against `S.M` over `libState`, lent the levels `0` and `1` of the calling goroutine's
thread token (`applyTok`: `History`'s join keeps the goroutine's level `2`), and
given one of client `id`'s per-call resources `P id` (a call budget: `remote`'s units); it returns
`Q id i o'` with its output `o'`, a per-call resource (exclusive) that `History` hands back for each
operation of its trace (`True` for `Run`). `calls P n`:
`n` of them, what each client starts with for its `ops` calls. `genSpecId gen inOk`: lintest's
`genSpec` with the fact `inOk id` on client `id`'s inputs, which `applySpecId` takes. Every other part
of `perclient.Run`'s specs is lintest's (`clockSpec`, `linInv`, `clientTok`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.lintest.perclient.Base
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.lintest.Defs

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace perclient

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.anishathalye.porcupine github_com.anishathalye.porcupine.Theory
open lintest

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable {σ : Type}

/-- `n` calls' worth of the per-call resource `P`. -/
def calls (P : IProp GF) : Nat → IProp GF
  | 0 => iprop(True)
  | n + 1 => iprop(P ∗ calls P n)

theorem calls_succ (P : IProp GF) (n : Nat) : calls P (n + 1) = iprop(P ∗ calls P n) := rfl

/-- What a client goroutine lends each call (see the file header): the levels `0` and `1` of its thread
token. `History`'s wait-group join (`TokJoinLS.lean`) keeps its level `2` in the goroutine's slot; the
cache's `Get` takes level `0`, the cache workload's reader pool level `1`. -/
def applyTok : IProp GF := iprop(levelTok 0 ∗ levelTok 1)

/-- **What `History`'s `wg.Add`s rest on** (perclient.go:53; `WaitGroup`'s counter is an `int32`, the
client goroutines added and not done): either fewer than `2^31` clients in all (`thr = false`,
Perennial's `WaitGroupJoin`, which bounds the counter by the `Add`s), or (`thr = true`) the adder's
level-`0` token with `2 * threadBound GF ≤ 2^31` (`TokJoinLS.lean`, which bounds it by the live
goroutines' level-`2` tokens and the pending level-`0` one). Given back by `addBudgetBack`. -/
def addBudget (thr : Bool) (clients : w64) : IProp GF :=
  if thr then iprop(levelTok 0 ∗ ⌜2 * threadBound GF ≤ 2 ^ 31⌝) else iprop(⌜sint.Z clients < 2 ^ 31⌝)

/-- What `History` gives back of `addBudget thr clients`: the level-`0` token, when it was given. -/
def addBudgetBack (thr : Bool) : IProp GF :=
  if thr then levelTok 0 else iprop(True)

/-- A library operation told its client's index (see the file header). -/
def applySpecId (S : ModelSpec GF σ) (inOk : w64 → GoInterface → IProp GF)
    (Q : w64 → GoInterface → GoInterface → IProp GF) (libState : σ → IProp GF)
    (Eapp : CoPset) (clients : w64) (P : Nat → IProp GF) (f : GoFunc) : IProp GF :=
  iprop(∀ (id : w64) (i : GoInterface),
    {{ ⌜0 ≤ sint.Z id ∧ sint.Z id < sint.Z clients⌝ ∗ inOk id i ∗ applyTok ∗ P (sint.nat id) }}
      <<{ ∀∀ s, libState s }>> (App (App (Val #f) (Val #id)) (Val #i)) @@ Eapp
    <<{ ∃∃ s' o, libState s' ∗ ⌜S.M.step s (i, o) = some s'⌝ }>>
    {{ (o' : GoInterface), RET #o'; ⌜∀ s, S.M.step s (i, o') = S.M.step s (i, o)⌝ ∗
        S.ioOk i o' ∗ Q id i o' ∗ applyTok }})

instance applySpecId_persistent (S : ModelSpec GF σ) (inOk : w64 → GoInterface → IProp GF)
    (Q : w64 → GoInterface → GoInterface → IProp GF) (libState : σ → IProp GF) (Eapp : CoPset) (clients : w64) (P : Nat → IProp GF) (f : GoFunc) :
    Persistent (applySpecId S inOk Q libState Eapp clients P f) := by
  unfold applySpecId; infer_instance

/-- **A library operation told its client's index, against a model family** (lintest's
`decApplySpecC`, `lintest/Defs.lean`, the form committing the decoding: remote's node 0 meets it from
`Do`'s prophecy of the reply's bytes): at its linearization point it commits a decoding `d` the
family's model `F.M` steps, and it returns an output `o` with `F.dOk i o d`. (`applySpecId S` gives it
at `LinFam.const S`: `applySpecId_const`.) -/
def decApplySpecId (F : LinFam GF σ) (inOk : w64 → GoInterface → IProp GF)
    (Q : w64 → GoInterface → GoInterface → IProp GF) (libState : σ → IProp GF)
    (Eapp : CoPset) (clients : w64) (P : Nat → IProp GF) (f : GoFunc) : IProp GF :=
  iprop(∀ (id : w64) (i : GoInterface),
    {{ ⌜0 ≤ sint.Z id ∧ sint.Z id < sint.Z clients⌝ ∗ inOk id i ∗ applyTok ∗ P (sint.nat id) }}
      <<{ ∀∀ s, libState s }>> (App (App (Val #f) (Val #id)) (Val #i)) @@ Eapp
    <<{ ∃∃ s' d, libState s' ∗ ⌜F.M.step s d = some s'⌝ }>>
    {{ (o : GoInterface), RET #o; F.dOk i o d ∗ Q id i o ∗ applyTok }})

instance decApplySpecId_persistent (F : LinFam GF σ) (inOk : w64 → GoInterface → IProp GF)
    (Q : w64 → GoInterface → GoInterface → IProp GF) (libState : σ → IProp GF) (Eapp : CoPset)
    (clients : w64) (P : Nat → IProp GF) (f : GoFunc) :
    Persistent (decApplySpecId F inOk Q libState Eapp clients P f) := by
  unfold decApplySpecId; infer_instance

/-- `applySpecId S` is `decApplySpecId` at the constant family. -/
theorem applySpecId_const (S : ModelSpec GF σ) (inOk : w64 → GoInterface → IProp GF)
    (Q : w64 → GoInterface → GoInterface → IProp GF) (libState : σ → IProp GF) (Eapp : CoPset)
    (clients : w64) (P : Nat → IProp GF) (f : GoFunc) :
    applySpecId S inOk Q libState Eapp clients P f ⊢
      decApplySpecId (LinFam.const S) inOk Q libState Eapp clients P f := by
  iintro #Ha
  unfold decApplySpecId
  iintro %id %i !> %Φ Hpre HAU
  iunfold applySpecId at Ha
  iapply Ha $$ %id %i Hpre
  inext
  imod HAU with ⟨%s, Hlib, Hk⟩
  imodintro
  iexists s
  iframe Hlib
  iintro %s' %o ⟨Hlib, %Hstep⟩
  imod Hk $$ %s' %(i, o) [Hlib] with Hk
  · iframe; ipureintro; exact Hstep
  imodintro
  iintro %o' ⟨%Heq, Hio, HQ, Htt⟩
  iapply Hk
  iframe HQ Htt
  dsimp only [LinFam.const]
  iframe Hio
  ipureintro
  exact Heq

/-- The input generator, told the client's index: `gen(id)` returns an input with `inOk id`. -/
def genSpecId (f : GoFunc) (inOk : w64 → GoInterface → IProp GF) : IProp GF :=
  iprop(∀ id : w64,
    {{ ⌜0 ≤ sint.Z id⌝ }} (App (Val #f) (Val #id)) {{ (i : GoInterface), RET #i; □ inOk id i }})

instance genSpecId_persistent (f : GoFunc) (inOk : w64 → GoInterface → IProp GF) :
    Persistent (genSpecId f inOk) := by
  unfold genSpecId; infer_instance

end defs

end perclient
end EtcdGrove
end Perennial
