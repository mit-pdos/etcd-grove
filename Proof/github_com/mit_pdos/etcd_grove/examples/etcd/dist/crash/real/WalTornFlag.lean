/- Lean-first (no Rocq counterpart).

The T3 torn flag's owner invariant (I-W, I-S; WAL lead 66, codex-1 #92 7678860193 and its conditions): one per-member
monotone flag `γT` (`ClusterNames.tornF id`, allocated clear by `tornFlags_alloc`), whose authority sits with the WAL's
owner under the same area `a` and incarnation `i` as the files at rest, and whose persistent lower bound
`monoNatLbOwn γT 1` is the non-return witness `NR`. Set (`1`) only where a torn incarnation with a nonempty writing
history is known (`walKeepR_vse`'s torn arm): then the files are `walRestTornAt` (WAL lead 62), which crosses any number
of crashes at incarnation `0` with the same history. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.real.WalTornRest

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel
namespace WalKeepR

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver
open Perennial.EtcdGrove.Robust (WalAbs walAbsOfHist walNz)

section tornFlag
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]

/-- **The T3 torn flag's authority with its invariant** (I-W, I-S): the flag `γT` is clear (`0`) or set (`1`); set, the
incarnation `i` of the area `a` is torn and the history `Hc` wrote something (`walNz Hc ≠ []`, codex-1's strengthening:
it excludes `walRestRepH`'s blank arms). Held by the WAL's owner beside the files at the same `a`, `i`, `Hc`. -/
def tornFlagR (γT : GName) (a : WalA GF) (i : Nat) (Hc : WalHist) : IProp GF :=
  iprop(∃ n : Nat, monoNatAuthOwn γT 1 n ∗ ⌜n ≤ 1⌝ ∗
    (⌜n = 1⌝ → (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W; WalFs.walTornI a.dir i) ∗
      ⌜walNz Hc ≠ []⌝))

instance tornFlagR_timeless (γT : GName) (a : WalA GF) (i : Nat) (Hc : WalHist) :
    Timeless (tornFlagR γT a i Hc) := by
  letI := a.ext; letI := a.semOk; letI := a.has
  unfold tornFlagR; infer_instance

/-- **The clear flag at any area, incarnation and history** (the fresh boot's: `memberShareD`'s
`monoNatAuthOwn (c.tornF id) 1 0`, and a clear flag across a crash). -/
theorem tornFlagR_clear (γT : GName) (a : WalA GF) (i : Nat) (Hc : WalHist) :
    monoNatAuthOwn (GF := GF) γT 1 0 ⊢ tornFlagR γT a i Hc := by
  iintro Ha
  iunfold tornFlagR
  iexists 0
  iframe Ha
  isplitr
  · ipureintro; omega
  iintro %h; exact absurd h (by omega)

/-- **The flag is clear, or set with its facts** (the two cases are different facts: a torn incarnation or not). -/
theorem tornFlagR_cases (γT : GName) (a : WalA GF) (i : Nat) (Hc : WalHist) :
    tornFlagR (GF := GF) γT a i Hc ⊢ monoNatAuthOwn γT 1 0 ∨
      monoNatAuthOwn γT 1 1 ∗ (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W; WalFs.walTornI a.dir i) ∗
        ⌜walNz Hc ≠ []⌝ := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iintro H
  iunfold tornFlagR at H
  icases H with ⟨%n, Ha, %hn, Hs⟩
  rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl
  · ileft; iexact Ha
  · iright
    icases Hs $$ %rfl with ⟨Ht, %hz⟩
    iframe Ha Ht
    ipureintro; exact hz

/-- **The mint** (`walKeepR_vse`'s torn arm): a torn incarnation with a nonempty writing history sets the flag, and
gives its lower bound (the non-return witness). -/
theorem tornFlagR_mint (γT : GName) (a : WalA GF) (i : Nat) (Hc : WalHist) (hz : walNz Hc ≠ []) :
    ⊢ tornFlagR (GF := GF) γT a i Hc -∗
      (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W; WalFs.walTornI a.dir i) ==∗
      tornFlagR γT a i Hc ∗ monoNatLbOwn γT 1 := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iintro H #Ht
  iunfold tornFlagR at H
  icases H with ⟨%n, Ha, %hn, -⟩
  imod mono_nat_own_update (γ := γT) 1 hn $$ Ha with ⟨Ha, #Hlb⟩
  imodintro
  iframe Hlb
  iunfold tornFlagR
  iexists 1
  iframe Ha
  isplitr
  · ipureintro; omega
  iintro -
  iframe Ht
  ipureintro; exact hz

/-- **The set flag read at its lower bound** (the open's `nr = true` arm and the owner-side `nrBlank`): the torn fact and
the nonempty history, the flag handed back. -/
theorem tornFlagR_lb (γT : GName) (a : WalA GF) (i : Nat) (Hc : WalHist) :
    ⊢ tornFlagR (GF := GF) γT a i Hc -∗ monoNatLbOwn γT 1 -∗
      tornFlagR γT a i Hc ∗ (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W; WalFs.walTornI a.dir i) ∗
        ⌜walNz Hc ≠ []⌝ := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iintro H #Hlb
  iunfold tornFlagR at H
  icases H with ⟨%n, Ha, %hn, Hs⟩
  ihave %hv := monoNatLbOwn_valid γT 1 n 1 $$ Ha Hlb
  have h1 : n = 1 := by omega
  ihave ⟨#Ht, %hz⟩ := Hs $$ %h1
  iframe Ht
  isplitl
  · iunfold tornFlagR
    iexists n
    iframe Ha
    isplitr
    · ipureintro; exact hn
    iintro -
    iframe Ht
    ipureintro; exact hz
  ipureintro; exact hz

/-- **A set flag crosses a crash with its files** (`walRestTornAt_crash`): at the new generation's incarnation `0`, the
same history and abstract state, still set. With `tornFlagR_clear` for a clear flag, the owner's flag crosses every
crash before `Start`. -/
theorem tornFlagR_crash_set (γT : GName) (a : WalA GF) (W' : WalFs.WalGS GF) (i : Nat) (Hc : WalHist) (w : WalAbs) :
    (letI := a.ext; letI := a.semOk; letI := a.has; WalFs.walCrashWal a.W W') ∗ monoNatAuthOwn (GF := GF) γT 1 1 ∗
      (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W; WalFs.walTornI a.dir i) ∗ ⌜walNz Hc ≠ []⌝ ∗
      walRestRepAt a i Hc w ⊢
      tornFlagR γT { a with W := W' } 0 Hc ∗ walRestRepAt { a with W := W' } 0 Hc w := by
  letI := a.ext; letI := a.semOk; letI := a.has
  iintro ⟨Hcw, Ha, #Ht, %hz, Hf⟩
  ihave Hr := walRestTornAt_crash a W' i Hc w $$ [Hcw Hf]
  · iframe Hcw
    iunfold walRestTornAt
    iframe Hf Ht
  iunfold walRestTornAt at Hr
  icases Hr with ⟨Hf', #Ht'⟩
  iframe Hf'
  iunfold tornFlagR
  iexists 1
  iframe Ha
  isplitr
  · ipureintro; omega
  iintro -
  iframe Ht'
  ipureintro; exact hz

end tornFlag

end WalKeepR
end Skel
end etcd_dist
end EtcdGrove
end Perennial
