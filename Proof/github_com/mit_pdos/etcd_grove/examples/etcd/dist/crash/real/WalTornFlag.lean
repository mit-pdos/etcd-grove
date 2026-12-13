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

/-! ## The flag in the restart store (WAL lead 78; ledger "The T3 torn flag in the restart store") -/

/-- **The restart store's flag** (I-W, I-S; WAL lead 78): the member's flag `γT` that the store names (`tornNmR`), clear
or set; set only before the handle step (`p.2 = none`), with the files at rest (`H = Hs0`, no drop record), a history
that wrote something, the store's incarnation `p.1` torn, and the mint permit `γm` deposited here. One fact in every
phase of the store; `n = 0` after the handle step. -/
def storeFlagR (a : WalA GF) (γw : GName) (p : PinR) (Hs0 H : WalHist) : IProp GF :=
  iprop(∃ (γT γm : GName) (n : Nat), tornNmR γw γT γm ∗ monoNatAuthOwn γT 1 n ∗ ⌜n ≤ 1⌝ ∗
    (⌜n = 1⌝ → ⌜p.2 = none ∧ H = Hs0 ∧ walNz Hs0 ≠ []⌝ ∗
      (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W; WalFs.walTornI a.dir p.1) ∗ token γm))

instance storeFlagR_timeless (a : WalA GF) (γw : GName) (p : PinR) (Hs0 H : WalHist) :
    Timeless (storeFlagR a γw p Hs0 H) := by
  letI := a.ext; letI := a.semOk; letI := a.has
  unfold storeFlagR; infer_instance

/-- **The code's side of the flag** (I-W, I-S; WAL lead 78): the store's names, and the mint permit (the flag is clear
and stays clear: setting it takes the permit) or the flag's lower bound. -/
def codeFlagR (γw : GName) : IProp GF :=
  iprop(∃ (γT γm : GName), tornNmR γw γT γm ∗ (token γm ∨ monoNatLbOwn γT 1))

instance codeFlagR_timeless (γw : GName) : Timeless (codeFlagR (GF := GF) γw) := by
  unfold codeFlagR; infer_instance

/-- **The store's flag from the flag at rest** (`storeR_allocW33`'s): the flag's authority at the files' incarnation
`i` and history `Hs0`, the store's names and a fresh permit give the store's flag at the closed pin `(i, none)` and the
code's side: the permit if the flag is clear, the lower bound (the permit in the store) if it is set. -/
theorem storeFlagR_alloc (a : WalA GF) (γw γT γm : GName) (i : Nat) (Hs0 : WalHist) :
    ⊢ tornFlagR (GF := GF) γT a i Hs0 -∗ tornNmR γw γT γm -∗ token γm -∗
      storeFlagR a γw ((i, none) : PinR) Hs0 Hs0 ∗ codeFlagR γw := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iintro Hf #Hn Htk
  icases tornFlagR_cases γT a i Hs0 $$ Hf with (Ha | ⟨Ha, #Ht, %hz⟩)
  · isplitl [Ha]
    · iunfold storeFlagR
      iexists γT, γm, 0
      iframe Hn Ha
      isplitr
      · ipureintro; omega
      iintro %h; exact absurd h (by omega)
    · iunfold codeFlagR
      iexists γT, γm
      iframe Hn
      ileft; iexact Htk
  · ihave #Hlb := monoNatLbOwn_get γT 1 1 $$ Ha
    isplitl [Ha Htk]
    · iunfold storeFlagR
      iexists γT, γm, 1
      iframe Hn Ha
      isplitr
      · ipureintro; omega
      iintro -
      iframe Ht Htk
      ipureintro; exact ⟨rfl, rfl, hz⟩
    · iunfold codeFlagR
      iexists γT, γm
      iframe Hn
      iright; iexact Hlb

/-- **The permit keeps the flag clear** (I-W, I-S): with the permit, the store's flag is `0`, so it holds at any pin and
history (the drop record, the handle step). -/
theorem storeFlagR_permit (a a' : WalA GF) (γw γT γm : GName) (p p' : PinR) (Hs0 Hs0' H H' : WalHist) :
    ⊢ storeFlagR (GF := GF) a γw p Hs0 H -∗ tornNmR γw γT γm -∗ token γm -∗
      storeFlagR a' γw p' Hs0' H' ∗ token γm := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iintro Hf #Hn Htk
  iunfold storeFlagR at Hf
  icases Hf with ⟨%γT', %γm', %n, #Hn', Ha, %hn, Hs⟩
  ihave %hnm := tornNmR_agree γw γT γT' γm γm' $$ Hn Hn'
  obtain ⟨_, rfl⟩ := hnm
  rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl
  · iframe Htk
    iunfold storeFlagR
    iexists γT', γm, 0
    iframe Hn' Ha
    isplitr
    · ipureintro; omega
    iintro %h; exact absurd h (by omega)
  · icases Hs $$ %rfl with ⟨-, -, Htk'⟩
    iexfalso; iapply token_exclusive γm $$ Htk Htk'

/-- **The mint** (`walKeepR_vse`'s torn arm, WAL lead 78): the permit, the store's incarnation torn and the files at rest
set the flag; the permit goes into the store and the code gets the lower bound. -/
theorem storeFlagR_mint (a : WalA GF) (γw γT γm : GName) (p : PinR) (Hs0 H : WalHist)
    (hp : p.2 = none ∧ H = Hs0 ∧ walNz Hs0 ≠ []) :
    ⊢ storeFlagR (GF := GF) a γw p Hs0 H -∗ tornNmR γw γT γm -∗ token γm -∗
      (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W; WalFs.walTornI a.dir p.1) ==∗
      storeFlagR a γw p Hs0 H ∗ monoNatLbOwn γT 1 := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iintro Hf #Hn Htk #Ht
  iunfold storeFlagR at Hf
  icases Hf with ⟨%γT', %γm', %n, #Hn', Ha, %hn, Hs⟩
  ihave %hnm := tornNmR_agree γw γT γT' γm γm' $$ Hn Hn'
  obtain ⟨rfl, rfl⟩ := hnm
  rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl
  · imod mono_nat_own_update (γ := γT) 1 (by omega : 0 ≤ 1) $$ Ha with ⟨Ha, #Hlb⟩
    imodintro
    iframe Hlb
    iunfold storeFlagR
    iexists γT, γm, 1
    iframe Hn Ha
    isplitr
    · ipureintro; omega
    iintro -
    iframe Ht Htk
    ipureintro; exact hp
  · icases Hs $$ %rfl with ⟨-, -, Htk'⟩
    iexfalso; iapply token_exclusive γm $$ Htk Htk'

/-- **The set flag read at its lower bound** (the open's lower-bound case): the store's incarnation torn, before the
handle step, at the files at rest. -/
theorem storeFlagR_lb (a : WalA GF) (γw γT γm : GName) (p : PinR) (Hs0 H : WalHist) :
    ⊢ storeFlagR (GF := GF) a γw p Hs0 H -∗ tornNmR γw γT γm -∗ monoNatLbOwn γT 1 -∗
      storeFlagR a γw p Hs0 H ∗ ⌜p.2 = none ∧ H = Hs0 ∧ walNz Hs0 ≠ []⌝ ∗
        (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W; WalFs.walTornI a.dir p.1) := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iintro Hf #Hn #Hlb
  iunfold storeFlagR at Hf
  icases Hf with ⟨%γT', %γm', %n, #Hn', Ha, %hn, Hs⟩
  ihave %hnm := tornNmR_agree γw γT γT' γm γm' $$ Hn Hn'
  obtain ⟨rfl, rfl⟩ := hnm
  ihave %hv := monoNatLbOwn_valid γT 1 n 1 $$ Ha Hlb
  have h1 : n = 1 := by omega
  subst h1
  icases Hs $$ %rfl with ⟨%hp, #Ht, Htk⟩
  iframe Ht
  isplitl
  · iunfold storeFlagR
    iexists γT, γm, 1
    iframe Hn Ha
    isplitr
    · ipureintro; omega
    iintro -
    iframe Ht Htk
    ipureintro; exact hp
  ipureintro; exact hp

/-- **The code's lower bound refutes the permit** (`walKeepR_open` at `nr = true`): the store holds the permit once the
flag is set. -/
theorem storeFlagR_lb_permit (a : WalA GF) (γw γT γm : GName) (p : PinR) (Hs0 H : WalHist) :
    ⊢ storeFlagR (GF := GF) a γw p Hs0 H -∗ tornNmR γw γT γm -∗ monoNatLbOwn γT 1 -∗ token γm -∗ False := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iintro Hf #Hn #Hlb Htk
  iunfold storeFlagR at Hf
  icases Hf with ⟨%γT', %γm', %n, #Hn', Ha, %hn, Hs⟩
  ihave %hnm := tornNmR_agree γw γT γT' γm γm' $$ Hn Hn'
  obtain ⟨rfl, rfl⟩ := hnm
  ihave %hv := monoNatLbOwn_valid γT 1 n 1 $$ Ha Hlb
  icases Hs $$ %(by omega) with ⟨-, -, Htk'⟩
  iapply token_exclusive γm $$ Htk Htk'

/-- **The store's flag across a crash** (I-W, I-S): its authority, clear, or set with the store's incarnation torn,
before the handle step and at the files at rest (`tornFlagR_crash_set`'s premises). -/
theorem storeFlagR_cases (a : WalA GF) (γw : GName) (p : PinR) (Hs0 H : WalHist) :
    ⊢ storeFlagR (GF := GF) a γw p Hs0 H -∗ ∃ γT γm, tornNmR γw γT γm ∗
      (monoNatAuthOwn γT 1 0 ∨ monoNatAuthOwn γT 1 1 ∗ ⌜p.2 = none ∧ H = Hs0 ∧ walNz Hs0 ≠ []⌝ ∗
        (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W; WalFs.walTornI a.dir p.1)) := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iintro Hf
  iunfold storeFlagR at Hf
  icases Hf with ⟨%γT, %γm, %n, #Hn, Ha, %hn, Hs⟩
  iexists γT, γm
  iframe Hn
  rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl
  · ileft; iexact Ha
  · icases Hs $$ %rfl with ⟨%hp, #Ht, -⟩
    iright
    iframe Ha Ht
    ipureintro; exact hp

/-- **A handed store's flag is clear** (the post-handoff crash). -/
theorem storeFlagR_handed (a : WalA GF) (γw : GName) (p : PinR) (Hs0 H : WalHist) (hp : p.2 ≠ none) :
    ⊢ storeFlagR (GF := GF) a γw p Hs0 H -∗ ∃ γT γm, tornNmR γw γT γm ∗ monoNatAuthOwn γT 1 0 := by
  iintro Hf
  icases storeFlagR_cases a γw p Hs0 H $$ Hf with ⟨%γT, %γm, #Hn, (Ha | ⟨-, %h, -⟩)⟩
  · iexists γT, γm; iframe Hn Ha
  · exact absurd h.1 hp

end tornFlag

end WalKeepR
end Skel
end etcd_dist
end EtcdGrove
end Perennial
